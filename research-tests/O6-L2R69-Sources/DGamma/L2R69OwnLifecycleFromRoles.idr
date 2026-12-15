module DGamma.L2R69OwnLifecycleFromRoles

import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R23ChainWord
import DGamma.L2R32LocatedWord
import DGamma.L2R69LifecycleOwnerRole
import DGamma.L2R69LocatedOwnerRole
import DGamma.L2R69OwnerActionRole
import DGamma.L2R69RoleOrderOK
import DGamma.L2R69RoleOrderSound
import DGamma.Metatheory
import Data.List
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Consume the role-order check on the caller's own native tape. This
||| is exactly the quantified root-own-lifecycle implication of CP3.
export
0 ownLifecycleFromRoles : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {initial, final : SystemState name key value world error} -> (run : Transitions initial final) ->
  (0 accepted : roleOrderOK ne (map ownerActionRole (chainWord run)) = True) ->
  {root : name} -> {component : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert root Root component) run) ->
  {action : Action name key value world error} -> (life : LocatedActionOccurrence action run) ->
  (0 active : isLifecycleAction action = True) -> (0 own : actionOwner action = root) ->
  LT (locatedActionOrdinal birth) (locatedActionOrdinal life)
ownLifecycleFromRoles ne run accepted {root} birth {action} life active own =
  roleOrderSound ne (map ownerActionRole (chainWord run)) root (locatedActionOrdinal birth) (locatedActionOrdinal life)
    accepted (locatedOwnerRole birth)
    (trans (locatedOwnerRole life) (trans (cong Just (lifecycleOwnerRole action active))
      (cong (\owner => Just (Just (Right owner))) own)))
