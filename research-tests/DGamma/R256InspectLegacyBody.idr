module DGamma.R256InspectLegacyBody

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.R227EmptyRootSyntax
import DGamma.R253SegmentOccurrence
import DGamma.R256InspectForcedHead
import DGamma.R256InspectLegacyCore
import DGamma.R256LegacyObstruction
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect the native core, then the attached segment. An empty attached
||| segment adds no obstruction. The returned location is on the entire body.
public export
0 r256InspectLegacyBody :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {actor : name} ->
  {first, final : SystemState name key value world error} -> {body : Transitions first final} ->
  ActorLifecycleOnly nameEq actor body -> Either (R256LegacyObstruction body) (LegacyActorOnly actor body)
r256InspectLegacyBody (ActorWithoutForcedRoots _ grammar) = r256InspectLegacyCore grammar
r256InspectLegacyBody {name} {key} {world} {error} {value} {nameEq} {actor} {first} {final}
    (ActorWithForcedRoots core grammar bundle forced) =
  case r256InspectLegacyCore grammar of
    Left (R256BlockedAt action hit rejected) =>
      Left (R256BlockedAt action (r253SegmentOccurrence NoTransitions core bundle Refl hit) rejected)
    Right legacy => finish core bundle forced legacy
  where
    0 finish : {cut : SystemState name key value world error} ->
      (spine : Transitions first cut) -> (attached : Transitions cut final) ->
      OrderedForcedRootBundle nameEq actor spine [] attached -> LegacyActorOnly actor spine ->
      Either (R256LegacyObstruction (appendTransitions spine attached)) (LegacyActorOnly actor (appendTransitions spine attached))
    finish spine NoTransitions _ legacy =
      Right (replace {p = LegacyActorOnly actor} (sym (emptyRootRightIdentity spine)) legacy)
    finish spine (MoreTransitions step rest) ordered legacy = case r256InspectForcedHead ordered of
      R256BlockedAt action hit rejected => Left (R256BlockedAt action
        (r253SegmentOccurrence spine (MoreTransitions step rest) NoTransitions
          (cong (appendTransitions spine) (emptyRootRightIdentity (MoreTransitions step rest))) hit) rejected)
