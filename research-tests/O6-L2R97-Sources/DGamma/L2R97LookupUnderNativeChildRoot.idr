module DGamma.L2R97LookupUnderNativeChildRoot

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings
import DGamma.L2R90ChildRootFrame

%default total
%unbound_implicits off

||| Pointwise read through the ordered two-head frame using the consumer
||| edge's actual decisions. No equality of decisions or registries.
export
0 lookupUnderNativeChildRoot : (ne : DecEq Nat) -> (wanted, root : Nat) ->
  (0 foreign : Not (wanted = root)) -> {moving : Component Bool (\_ => Unit) Unit String} ->
  {child : Fiber Nat Bool (\_ => Unit) Unit String} ->
  (0 old, reached : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 frame : ChildRootFrame root moving child old reached) ->
  lookupFiber @{ne} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} wanted (registry reached) =
    lookupFiber @{ne} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} wanted (registry old)
lookupUnderNativeChildRoot ne wanted root foreign {moving} {child}
    (MkSystemState _ (MkCoeffectContext base _)) (MkSystemState _ (MkCoeffectContext rows _))
    (MkChildRootFrame tail old reached) =
  trans (cong read (cong snapshotBindings reached))
    (trans (compareChild 5 (decEq @{ne} wanted 5) Refl) (sym (cong read (cong snapshotBindings old))))
  where
    0 read : List (Binding Nat (FiberAt Nat Bool (\_ => Unit) Unit String)) -> Maybe (Fiber Nat Bool (\_ => Unit) Unit String)
    read = lookupEntries @{ne} {value = FiberAt Nat Bool (\_ => Unit) Unit String} wanted

    0 compareRoot : (decision : Dec (wanted = root)) -> (0 seen : decEq @{ne} wanted root = decision) ->
      read (Bind root (freshFiber moving Root) :: tail) = read tail
    compareRoot (Yes same) seen = absurd (foreign same)
    compareRoot (No _) seen = rewrite seen in Refl

    0 compareChild : (head : Nat) -> (decision : Dec (wanted = head)) -> (0 seen : decEq @{ne} wanted head = decision) ->
      read (Bind head child :: Bind root (freshFiber moving Root) :: tail) = read (Bind head child :: tail)
    compareChild _ (Yes Refl) seen = rewrite seen in Refl
    compareChild _ (No _) seen = rewrite seen in compareRoot (decEq @{ne} wanted root) Refl
