module DGamma.L2R108ChildBornLookup

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings
import DGamma.L2R108ChildInsertSnapshot

%default total
%unbound_implicits off

||| Query the authenticated inserted head under the observer's own name decisions.
export
0 checkedChildBirthLookup : {name, key, world, error : Type} -> {value : key -> Type} -> (ne, obs : DecEq name) -> (ke : DecEq key) -> (owner, chosen : name) ->
  (child : Component key value world error) -> (a, b : SystemState name key value world error) ->
  (0 actual : checkedApplyAction @{ne} @{ke} (OInsert chosen (ChildOf owner) child) a = Just (OInsertTag, b)) ->
  lookupFiber @{obs} {name} {key} {world} {error} {value}
    chosen (registry b) = Just (freshFiber child (ChildOf owner))
checkedChildBirthLookup {name} {key} {world} {error} {value} ne obs ke owner chosen child a (MkSystemState ambient (MkCoeffectContext entries uniq)) actual =
  trans (cong read (cong snapshotBindings (checkedChildBirthSnapshot ne ke owner chosen child a
    (MkSystemState ambient (MkCoeffectContext entries uniq)) actual))) (headSeen (decEq @{obs} chosen chosen) Refl)
  where
    0 read : List (Binding name (FiberAt name key value world error)) -> Maybe (Fiber name key value world error)
    read = lookupEntries @{obs} {value = FiberAt name key value world error} chosen

    0 headSeen : (d : Dec (chosen = chosen)) -> (0 obsEq : decEq @{obs} chosen chosen = d) ->
      read (Bind chosen (freshFiber child (ChildOf owner)) :: bindings (registry a)) = Just (freshFiber child (ChildOf owner))
    headSeen (Yes Refl) obsEq = rewrite obsEq in Refl
    headSeen (No contrary) _ = void (contrary Refl)
