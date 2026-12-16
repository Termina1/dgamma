module DGamma.L2R90ChildRootTarget

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R90ChildRootFrame

%default total
%unbound_implicits off

||| During the two actor2 controls, both fresh heads are inactive. The
||| native first-active-provider read sees exactly the shared tail, even
||| if the moved Root declares provisions.
export
0 childRootTarget : {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (old, current : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (owner : Fiber Nat Bool (\_ => Unit) Unit String) ->
  (0 frame : ChildRootFrame root comp (freshFiber (smallComponent False) (ChildOf 2)) old current) ->
  targetFiber @{fst fixtureDictionaries} @{snd fixtureDictionaries} owner (registry current) =
    targetFiber @{fst fixtureDictionaries} @{snd fixtureDictionaries} owner (registry old)
childRootTarget old current (MkFiber comp home True table life) frame = Refl
childRootTarget {root} {comp} old current (MkFiber owner home False table life) (MkChildRootFrame rows left right) =
  resolve (dependencies (componentDependencies owner))
  where
    0 provider : (wanted : Bool) ->
      providerOf @{fst fixtureDictionaries} @{snd fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
        {value = \_ => Unit} wanted (registry current) =
      providerOf @{fst fixtureDictionaries} @{snd fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
        {value = \_ => Unit} wanted (registry old)
    provider wanted = trans (cong scan (cong snapshotBindings right)) (sym (cong scan (cong snapshotBindings left)))
      where
        scan : List (Binding Nat (FiberAt Nat Bool (\_ => Unit) Unit String)) -> Maybe Nat
        scan = providerIn @{fst fixtureDictionaries} @{snd fixtureDictionaries} wanted

    0 resolve : (deps : List Bool) -> resolveView @{fst fixtureDictionaries} @{snd fixtureDictionaries}
      {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} deps (registry current) =
      resolveView @{fst fixtureDictionaries} @{snd fixtureDictionaries}
        {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} deps (registry old)
    resolve [] = Refl
    resolve (wanted :: tail) = observe (providerOf @{fst fixtureDictionaries} @{snd fixtureDictionaries}
      {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} wanted (registry old)) Refl
      where
        0 observe : (seen : Maybe Nat) -> (0 read : providerOf @{fst fixtureDictionaries} @{snd fixtureDictionaries}
          {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} wanted (registry old) = seen) ->
          resolveView @{fst fixtureDictionaries} @{snd fixtureDictionaries}
            {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} (wanted :: tail) (registry current) =
          resolveView @{fst fixtureDictionaries} @{snd fixtureDictionaries}
            {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} (wanted :: tail) (registry old)
        observe Nothing read = rewrite trans (provider wanted) read in rewrite read in Refl
        observe (Just found) read = rewrite trans (provider wanted) read in rewrite read in
          cong (map (ProviderView found)) (resolve tail)
