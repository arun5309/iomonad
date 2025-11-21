#include <string>
#include <iostream>
#include <concepts>
#include <functional>
#include <utility>
#include <tuple>
#include <type_traits>

struct UnitNonConst{};
using Unit = UnitNonConst const;

struct WorldNonConst{};
using World = WorldNonConst const;

template <class T>
using WorldT = std::function<std::pair<T const, World>(World)> const;

template <class A, class B>
struct IOMonadBindEvaluation {
  WorldT<B> const out;

  static constexpr bool is_well_defined = true;

  using Self = IOMonadBindEvaluation;
  using Arg1 = WorldT<A> const;
  using Arg2 = std::function<WorldT<B>(A)> const;

  IOMonadBindEvaluation(Arg1 wta, Arg2 atowtb) : out{
      [=](World world1) -> std::pair<B, World> const {
        auto [a, world2] = wta(world1);
        static_assert(std::is_same_v<decltype(a), A const>);
        static_assert(std::is_same_v<decltype(world2), World const>);
        return atowtb(a)(world2);
      }
  } {}
};

template <class U, class V>
IOMonadBindEvaluation(U, V) -> IOMonadBindEvaluation<
  typename decltype(std::function{std::declval<U>()})::result_type::first_type,
  typename decltype(std::function{std::declval<V>()})::result_type::result_type::first_type>;

template <class A, class B, class I>
struct IOMonadBindComposition {
  std::function<WorldT<B>(A)> const out;

  static constexpr bool is_well_defined = true;

  using Self = IOMonadBindComposition; 
  using Arg1 = std::function<WorldT<I>(A)> const;
  using Arg2 = std::function<WorldT<B>(I)> const;

  IOMonadBindComposition(Arg1 atowti, Arg2 itowtb) : out {
    [=](A&& a) -> WorldT<B> const {
      auto const wti = atowti(a);
      return [=](World world1) -> std::pair<B const, World> {
        auto const [i, world2] = wti(world1);
        return itowtb(i)(world2);
      };
    }
  } {}  
};


template<class T> 
struct function_traits;  

template<class R, class... Args> 
struct function_traits<std::function<R(Args...)>>
{
    static constexpr std::size_t nargs = sizeof...(Args);

    using result_type = R;

    template <std::size_t i>
    struct arg
    {
        using type = std::tuple_element<i, std::tuple<Args...>>::type;
    };

    template <std::size_t i>
    using arg_t = arg<i>::type;
};

template <class U, class V>
IOMonadBindComposition(U, V) -> IOMonadBindComposition<
  typename function_traits<decltype(std::function{std::declval<U>()})>::template arg_t<0>,
  typename decltype(std::function{std::declval<V>()})::result_type::result_type::first_type,
  typename decltype(std::function{std::declval<U>()})::result_type::result_type::first_type
>;

template <class U, class V>
struct IOMonadBind;

template <class U, class V> requires requires { IOMonadBindEvaluation(std::declval<U>(), std::declval<V>()); }
struct IOMonadBind<U, V> {
  using type = decltype(IOMonadBindEvaluation(std::declval<U>(), std::declval<V>()));
};

template <class U, class V> requires requires { IOMonadBindComposition(std::declval<U>(), std::declval<V>()); }
struct IOMonadBind<U, V> {
  using type = decltype(IOMonadBindComposition(std::declval<U>(), std::declval<V>()));
};

template <class U, class V>
using IOMonadBind_t = IOMonadBind<U, V>::type;

template <class U, class V>
using IOMonadBind_out_t = decltype(IOMonadBind_t<U, V>::out);

template <class U, class V>
struct IOMonadBindHelper {
  IOMonadBind_out_t<U, V> const out;
  using Temp = IOMonadBind_t<U, V>;

  IOMonadBindHelper(U u, V v) : out {
    Temp{u, v}.out
  } {}
};

template <class U, class V>
IOMonadBindHelper(U, V) -> IOMonadBindHelper<U, V>;

// Only evaluatable cases
template <class A, class B>
auto io_monad_bind(WorldT<A> const wta, std::function<WorldT<B>(A)> const atowtb) -> WorldT<B> {
  return IOMonadBindHelper{wta, atowtb}.out;
}

template <class U, class V>
auto operator>>=(U wta, V atowtb) -> IOMonadBind_out_t<U, V> const {
  return IOMonadBindHelper{wta, atowtb}.out;
}

// Impure function
auto printStr(std::string const& s, World world) -> World {
  std::cout << s;
  return world;
}

// Impure function
auto readStr(World world) -> std::pair<std::string const, World> {
  std::string s;
  std::cin >> s;
  return {s, world};
} 

auto readStrT(World world) -> std::pair<std::string const, World> {
  return readStr(world);
}

static_assert(std::is_convertible_v<decltype(readStrT), WorldT<std::string const>>);

auto printStrT(std::string const& s, World world) -> std::pair<Unit, World> {
  return {{}, printStr(s, world)};
} 

static_assert(std::is_convertible_v<decltype(printStrT), std::function<std::pair<Unit, World>(std::string const&, World)>>);

auto main() -> int {
  auto const p1 = [](World world) -> std::pair<Unit, World> {
    return printStrT("What is your name?\n", world);
  };
  static_assert(std::is_convertible_v<decltype(p1), WorldT<Unit>>);
  auto const r1 = [](Unit /*unit*/) -> WorldT<std::string const> {
      return readStrT;
  };
  static_assert(std::is_convertible_v<decltype(r1), std::function<WorldT<std::string const>(Unit)>>);
  auto const p2 = [](std::string const& name) -> WorldT<Unit> {
    return [=](World world) -> std::pair<Unit, World> {
      return printStrT("Hello " + name + "\n", world);
    };
  };
  static_assert(std::is_convertible_v<decltype(p2), std::function<WorldT<Unit>(std::string const&)>>);

  // Uncomment one of the below lines defining io_main

  // No type inference (only evaluatable cases)
  // auto const io_main = io_monad_bind<std::string const, Unit>(io_monad_bind<Unit, std::string const>(p1, r1), p2);

  // Type inference but still a little inconvinient
  // auto const io_main = IOMonadBindHelper(IOMonadBindHelper(p1, r1).out, p2).out;

  // Type inference working with evaluatable cases
  // auto const io_main = (p1 >>= r1) >>= p2;
  
  // Type inference working with composition cases
  auto const io_main = p1 >>= (r1 >>= p2);
  
  // Only below part is impure within main
  io_main(World{});
}
