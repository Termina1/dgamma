module DGamma.CP5L3R51RetainedFrameRead

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4DeletionSelectedForeignLifecycleAdvanceOutcome
import DGamma.CP4RecoveryEffectRespect
import DGamma.CP5L3R51ForeignEdgeRead
import DGamma.CP5L3R51ProjectionDecEq
import DGamma.CP5L3R51RetireProjection
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the exact two Frame roles of the surviving R48 spine. In particular
||| the own Retire branch is not passed as a foreign Definition-60 move.
public export
0 l3r51RetainedFrameRead :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last, before, afterState : SystemState name key value world error} ->
  {trace : Transitions first last} -> {actor : name} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (stage : IteratorStage name key world error value actor trace) ->
  TraceIndependent name key world error value keyEq trace ->
  (edge : Transition before afterState) -> OccursIn edge trace ->
  Either (Not (actor = actionOwner (transitionAction edge))) (transitionAction edge = ORetire actor) ->
  IteratorOutcomeAgreement name key value world error keyEq
    (iteratorStageOutcome stage (projectEffectState @{nameEq} afterState))
    (iteratorStageOutcome stage (projectEffectState @{nameEq} before))
l3r51RetainedFrameRead nameEq keyEq stage independent edge occurs (Left distinct) =
  l3r51ForeignEdgeRead nameEq keyEq stage independent edge occurs distinct
l3r51RetainedFrameRead {name} {key} {world} {error} {value} {before} {afterState} {actor}
    nameEq keyEq stage _ (Fired edgeNameEq edgeKeyEq action tag checked) _ (Right ownRetire) =
  case ownRetire of
    Refl => iteratorOutcomeAgreementTransitive
      (iteratorStageOutcomeRelated keyEq stage
        (projectEffectState @{nameEq} afterState) (projectEffectState @{edgeNameEq} afterState)
        (l3r51ProjectionDecEq keyEq nameEq edgeNameEq afterState))
      (iteratorOutcomeAgreementTransitive
        (retireRead (l3r51RetireProjection edgeNameEq edgeKeyEq actor tag before afterState checked))
        (iteratorStageOutcomeRelated keyEq stage
          (projectEffectState @{edgeNameEq} before) (projectEffectState @{nameEq} before)
          (l3r51ProjectionDecEq keyEq edgeNameEq nameEq before)))
  where
    0 retireRead : EffectStateRelated edgeKeyEq (projectEffectState @{edgeNameEq} before) (projectEffectState @{edgeNameEq} afterState) ->
      IteratorOutcomeAgreement name key value world error keyEq
        (iteratorStageOutcome stage (projectEffectState @{edgeNameEq} afterState))
        (iteratorStageOutcome stage (projectEffectState @{edgeNameEq} before))
    retireRead (MkEffectStateRelated ambient rows) = iteratorStageOutcomeRelated keyEq stage
      (projectEffectState @{edgeNameEq} afterState) (projectEffectState @{edgeNameEq} before)
      (MkEffectStateRelated (sym ambient) (\selected => sym (rows selected)))
