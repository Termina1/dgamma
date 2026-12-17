module DGamma.L2R90ChildRootLookup

import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings
import DGamma.L2R10OrdinalData
import DGamma.L2R90ChildRootFrame

%default total
%unbound_implicits off

||| Lookups off the moved name agree through the actual ordered frame.
||| A query of the Child5 head itself still sees that very head.
export
0 childRootLookup : (wanted, root : Nat) -> (0 foreign : Not (wanted = root)) ->
  {comp : Component Bool (\_ => Unit) Unit String} -> {child : Fiber Nat Bool (\_ => Unit) Unit String} ->
  (old, current : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 frame : ChildRootFrame root comp child old current) ->
  lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
    {value = \_ => Unit} wanted (registry current) = lookupFiber @{fst fixtureDictionaries}
      {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} wanted (registry old)
childRootLookup wanted root foreign {comp} {child}
    (MkSystemState _ (MkCoeffectContext base _)) (MkSystemState _ (MkCoeffectContext rows _))
    (MkChildRootFrame tail old reached) =
  trans (cong read (cong snapshotBindings reached))
    (trans (compareChild (decEq @{fst fixtureDictionaries} wanted 5) Refl) (sym (cong read (cong snapshotBindings old))))
  where
    read : List (Binding Nat (FiberAt Nat Bool (\_ => Unit) Unit String)) -> Maybe (Fiber Nat Bool (\_ => Unit) Unit String)
    read = lookupEntries @{fst fixtureDictionaries} {value = FiberAt Nat Bool (\_ => Unit) Unit String} wanted

    0 compareRoot : (decision : Dec (wanted = root)) -> (0 seen : decEq @{fst fixtureDictionaries} wanted root = decision) ->
      read (Bind root (freshFiber comp Root) :: tail) = read tail
    compareRoot (Yes same) seen = absurd (foreign same)
    compareRoot (No _) seen = rewrite seen in Refl

    0 compareChild : (decision : Dec (wanted = 5)) -> (0 seen : decEq @{fst fixtureDictionaries} wanted 5 = decision) ->
      read (Bind 5 child :: Bind root (freshFiber comp Root) :: tail) = read (Bind 5 child :: tail)
    compareChild (Yes same) seen =
      replace {p = \query =>
        lookupEntries @{fst fixtureDictionaries} {value = FiberAt Nat Bool (\_ => Unit) Unit String}
          query (Bind 5 child :: Bind root (freshFiber comp Root) :: tail) =
        lookupEntries @{fst fixtureDictionaries} {value = FiberAt Nat Bool (\_ => Unit) Unit String}
          query (Bind 5 child :: tail)} (sym same) Refl
    compareChild (No _) seen = rewrite seen in compareRoot (decEq @{fst fixtureDictionaries} wanted root) Refl
