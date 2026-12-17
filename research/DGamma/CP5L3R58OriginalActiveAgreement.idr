module DGamma.CP5L3R58OriginalActiveAgreement

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionFrameCore
import DGamma.CP5L3R48OriginalUndo
import DGamma.CP5L3R48OriginalUndoPair
import DGamma.CP5L3R48ProgramOffset
import DGamma.CP5L3R56LastOpeningPath
import DGamma.CP5L3R58FirstExchangeNoDemand
import DGamma.CP5L3R58FoldOriginalSpines
import DGamma.CP5L3R58LastOpeningSplit
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Relate the exact stored Active accumulators and the actual ordered
||| Active tables of the two supplied original R48 readings. Do not assume
||| empty demand: when a head exists, its actual exchanged success gives it.
public export
0 l3r58OriginalActiveAgreement :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR} -> {actor : name} ->
  {component : Component key value world error} -> {parentL : Parent name} -> {bitL : Bool} ->
  {tableL : OwnedTable key value (componentProvisions component)} ->
  {undoL : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {viewL : View name (dependencies (componentDependencies component))} ->
  (pair : L3R48OriginalUndoPair inputs actor component parentL bitL tableL undoL viewL) ->
  TraceIndependent name key world error value keyEq tapeL -> TraceIndependent name key world error value keyEq tapeR ->
  (0 empty : bindings (registry initial) = []) ->
  AlignedTransitions name key world error value nameEq keyEq tapeL -> AlignedTransitions name key world error value nameEq keyEq tapeR ->
  (AccumulatorRelated undoL (peerStoredUndo pair),
   bindings (ownedValues tableL) = bindings (ownedValues (peerUndoTable pair)))
l3r58OriginalActiveAgreement {name} {key} {world} {error} {value} {nameEq} {keyEq} {initial} {endL} {endR} {inputs}
    {actor} {component} {parentL} {bitL} {tableL} {undoL} {viewL} pair independentL independentR empty alignedL alignedR =
  case l3r58FoldOriginalSpines (componentProgram component) demandAtHead independentL independentR
      (appendTransitions (traceBeforeLastOpening (nativeOpening (leftOriginalUndo pair)))
        (MoreTransitions (beginTransition (lastOpeningStep (nativeOpening (leftOriginalUndo pair)))) NoTransitions))
      (l3r58LastOpeningSplit (nativeOpening (leftOriginalUndo pair)))
      (appendTransitions (traceBeforeLastOpening (nativeOpening (rightOriginalUndo pair)))
        (MoreTransitions (beginTransition (lastOpeningStep (nativeOpening (rightOriginalUndo pair)))) NoTransitions))
      (l3r58LastOpeningSplit (nativeOpening (rightOriginalUndo pair)))
      (originalUndoSpine (leftOriginalUndo pair)) (originalUndoSpine (rightOriginalUndo pair))
      (projectEffectState @{nameEq} initial) (projectEffectState @{nameEq} initial)
      (l3r56LastOpeningPath nameEq keyEq actor (nativeOpening (leftOriginalUndo pair)) empty alignedL independentL)
      (l3r56LastOpeningPath nameEq keyEq (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
        (nativeOpening (rightOriginalUndo pair)) empty alignedR independentR)
      Refl (originRows initial empty) localStateRuntimeReflexive of
    (accumulators, projected) => (accumulators, trans
      (sym (cong bindings (projectedActorTable nameEq actor endL (MkFiber component parentL bitL tableL (Active undoL viewL))
        (originalUndoLookup (leftOriginalUndo pair)))))
      (trans projected (cong bindings (projectedActorTable nameEq (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
        endR (MkFiber component (peerUndoParent pair) (peerUndoBit pair) (peerUndoTable pair) (Active (peerStoredUndo pair) (peerUndoView pair)))
        (originalUndoLookup (rightOriginalUndo pair))))))
  where
    0 demandAtHead : {head : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
      {tail : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
      componentProgram component = head :: tail -> dependencies (componentDependencies component) = []
    demandAtHead {head} {tail} exact = l3r58FirstExchangeNoDemand (leftOriginalUndo pair)
      (replace {p = \code => L3R48ProgramOffset code Z head tail} (sym exact) L3R48OffsetHere) empty alignedL independentL

    0 originRows : (state : SystemState name key value world error) -> bindings (registry state) = [] ->
      bindings (effectTables (projectEffectState @{nameEq} state) actor) =
      bindings (effectTables (projectEffectState @{nameEq} state) (renameForward (currentNameBijection (endpointRenaming inputs)) actor))
    originRows (MkSystemState _ (MkCoeffectContext entries _)) observed = case observed of Refl => Refl
