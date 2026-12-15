module DGamma.R273InspectPendingInterval

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R239PhysicalTail
import DGamma.R247InspectOwnerCore
import DGamma.R262ExteriorViolation
import DGamma.R262InspectExterior
import DGamma.R273CheckInstalled
import DGamma.R273PendingChecks
import DGamma.R273PendingFailure
import DGamma.R273PendingInterval
import DGamma.R273UninstalledAt

%default total
%unbound_implicits off

||| The absence of a surviving Finish does not decide the other fields.
||| Check both full exteriors, every body boundary, final activity and
||| actual body ownership independently on the reached tape.
public export
0 r273InspectPendingInterval : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner, root : name} ->
  {component : Component key value world error} -> {beginAt, pendingAt : Nat} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {pending : R239MeasuredSite (OInsert root Root component) OInsertTag pendingAt tape} ->
  (observed : R273PendingInterval nameEq keyEq owner root component beginAt pendingAt pending) ->
  Either (R273PendingFailure nameEq owner (earlier observed) (body observed) (exterior observed)) (R273PendingChecks observed)
r273InspectPendingInterval {name} {key} {world} {error} {value} {nameEq} {keyEq} {owner} {final} observed =
  case r262InspectExterior nameEq owner (earlier observed) of
    Left first => Left (Left first)
    Right before => case r262InspectExterior nameEq owner (exterior observed) of
      Left last => Left (Right (Left last))
      Right after => case r273CheckInstalled nameEq keyEq owner (body observed) (bodyAligned observed) of
        Left missing => Left (Right (Right (Left missing)))
        Right installed => finish before after installed (supportedActiveAt @{nameEq} owner final) Refl
  where
    0 finish : NoLifecycleBy owner (earlier observed) -> NoLifecycleBy owner (exterior observed) ->
      InstalledTrace name key world error value nameEq keyEq owner (body observed) ->
      (active : Bool) -> supportedActiveAt @{nameEq} owner final = active ->
      Either (R273PendingFailure nameEq owner (earlier observed) (body observed) (exterior observed)) (R273PendingChecks observed)
    finish _ _ _ False inactive = Left (Right (Right (Right (Left inactive))))
    finish before after installed True active = own (r247InspectOwnerCore nameEq owner (body observed)) Refl
      where
        0 own : (readback : Maybe (ActorLifecycleCore nameEq owner (body observed))) ->
          r247InspectOwnerCore nameEq owner (body observed) = readback ->
          Either (R273PendingFailure nameEq owner (earlier observed) (body observed) (exterior observed)) (R273PendingChecks observed)
        own Nothing rejected = Left (Right (Right (Right (Right rejected))))
        own (Just grammar) _ = Right (MkR273PendingChecks before after installed active grammar)
