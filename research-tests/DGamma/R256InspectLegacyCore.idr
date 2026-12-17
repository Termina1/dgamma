module DGamma.R256InspectLegacyCore

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.R256LegacyObstruction
import DGamma.R256PrependObstruction
import DGamma.R256YieldShape
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow the real core spine until a child control or the end.
public export
0 r256InspectLegacyCore :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {actor : name} ->
  {first, final : SystemState name key value world error} -> {body : Transitions first final} ->
  ActorLifecycleCore nameEq actor body -> Either (R256LegacyObstruction body) (LegacyActorOnly actor body)
r256InspectLegacyCore CoreLifecycleEnd = Right LegacyActorEnd
r256InspectLegacyCore (CoreLifecycleStep step rest native owned tail) = case r256InspectLegacyCore tail of
  Left blocked => Left (r256PrependObstruction step blocked)
  Right legacy => Right (LegacyActorStep step rest native owned legacy)
r256InspectLegacyCore (CoreYieldedRegistrationStep step rest inserted tail) = case r256InspectLegacyCore tail of
  Left blocked => Left (r256PrependObstruction step blocked)
  Right legacy => Right (LegacyActorYield step rest inserted legacy)
r256InspectLegacyCore (CoreChildRetireStep step rest child _ _ _ action _) =
  Left (R256BlockedAt (ORetire child) (MkLocatedActionOccurrence _ _ NoTransitions step rest action Refl) Refl)
r256InspectLegacyCore (CoreChildRemoveStep step rest child _ _ _ action _) =
  Left (R256BlockedAt (ORemove child) (MkLocatedActionOccurrence _ _ NoTransitions step rest action Refl) Refl)
