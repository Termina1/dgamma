module DGamma.CP5L3R51ForeignEdgeRead

import DGamma.Calculus
import DGamma.CP4DeletionSelectedForeignLifecycleAdvanceOutcome
import DGamma.CP4RecoveryEffectRespect
import DGamma.CP5L3R51OriginalForeignOutcome
import DGamma.CP5L3R51ProjectionDecEq
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Lift the native edge comparison into the fixed physical-cut coordinate.
||| The edge's Fired dictionaries still govern the actual generator.
public export
0 l3r51ForeignEdgeRead :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last, before, afterState : SystemState name key value world error} ->
  {trace : Transitions first last} -> {actor : name} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (stage : IteratorStage name key world error value actor trace) ->
  TraceIndependent name key world error value keyEq trace ->
  (edge : Transition before afterState) -> (0 occurs : OccursIn edge trace) ->
  Not (actor = actionOwner (transitionAction edge)) ->
  IteratorOutcomeAgreement name key value world error keyEq
    (iteratorStageOutcome stage (projectEffectState @{nameEq} afterState))
    (iteratorStageOutcome stage (projectEffectState @{nameEq} before))
l3r51ForeignEdgeRead {before} {afterState} nameEq keyEq stage independent
    (Fired edgeNameEq edgeKeyEq action tag checked) occurs distinct =
  iteratorOutcomeAgreementTransitive
    (iteratorStageOutcomeRelated keyEq stage
      (projectEffectState @{nameEq} afterState) (projectEffectState @{edgeNameEq} afterState)
      (l3r51ProjectionDecEq keyEq nameEq edgeNameEq afterState))
    (iteratorOutcomeAgreementTransitive
      (l3r51OriginalForeignOutcome keyEq edgeNameEq edgeKeyEq stage independent
        before afterState action tag checked occurs distinct)
      (iteratorStageOutcomeRelated keyEq stage
        (projectEffectState @{edgeNameEq} before) (projectEffectState @{nameEq} before)
        (l3r51ProjectionDecEq keyEq edgeNameEq nameEq before)))
