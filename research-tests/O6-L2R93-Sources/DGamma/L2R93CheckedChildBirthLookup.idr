module DGamma.L2R93CheckedChildBirthLookup

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings
import DGamma.L2R93CheckedChildBirthSnapshot

%default total
%unbound_implicits off

||| Query the authenticated inserted head under the observer's own name decisions.
export
0 checkedChildBirthLookup : (ne, obs : DecEq Nat) -> (ke : DecEq Bool) ->
  (child : Component Bool (\_ => Unit) Unit String) -> (a, b : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 actual : checkedApplyAction @{ne} @{ke} (OInsert 5 (ChildOf 2) child) a = Just (OInsertTag, b)) ->
  lookupFiber @{obs} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    5 (registry b) = Just (freshFiber child (ChildOf 2))
checkedChildBirthLookup ne obs ke child a (MkSystemState ambient (MkCoeffectContext entries uniq)) actual =
  trans (cong read (cong snapshotBindings (checkedChildBirthSnapshot ne ke child a
    (MkSystemState ambient (MkCoeffectContext entries uniq)) actual))) (headSeen (decEq @{obs} 5 5) Refl)
  where
    0 read : List (Binding Nat (FiberAt Nat Bool (\_ => Unit) Unit String)) -> Maybe (Fiber Nat Bool (\_ => Unit) Unit String)
    read = lookupEntries @{obs} {value = FiberAt Nat Bool (\_ => Unit) Unit String} 5

    0 headSeen : (d : Dec (the Nat 5 = 5)) -> (0 obsEq : decEq @{obs} 5 5 = d) ->
      read (Bind 5 (freshFiber child (ChildOf 2)) :: bindings (registry a)) = Just (freshFiber child (ChildOf 2))
    headSeen (Yes Refl) obsEq = rewrite obsEq in Refl
    headSeen (No contrary) _ = void (contrary Refl)
