module DGamma.CP5L3R58AtMatchedOffsetForward

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48IteratorStageAtYield
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R48OpeningGeneration
import DGamma.CP5L3R48OriginalUndo
import DGamma.CP5L3R48OriginalUndoPair
import DGamma.CP5L3R48OriginalYieldAtOffset
import DGamma.CP5L3R48PairedOriginalYields
import DGamma.CP5L3R48ProgramOffset
import DGamma.CP5L3R48StampedYield
import DGamma.CP5L3R56ForeignPath
import DGamma.CP5L3R58MatchedForward
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Specialize the two-sided exchange to an exact matched program offset
||| on the two independently read surviving original activations.
public export
0 l3r58AtMatchedOffsetForward :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR} -> {actor : name} ->
  {component : Component key value world error} -> {parentL : Parent name} -> {bitL : Bool} ->
  {tableL : OwnedTable key value (componentProvisions component)} ->
  {undoL : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {viewL : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  {offset : Nat} ->
  (pair : L3R48OriginalUndoPair inputs actor component parentL bitL tableL undoL viewL) ->
  (position : L3R48ProgramOffset (componentProgram component) offset step rest) ->
  TraceIndependent name key world error value keyEq tapeL -> TraceIndependent name key world error value keyEq tapeR ->
  (left, right : EffectState name key value world) ->
  L3R56ForeignPath keyEq actor tapeL left (projectEffectState @{nameEq} (actionBeforeState (atYieldOccurrence (stampedYield (fst (l3r48PairedOriginalYields pair position)))))) ->
  L3R56ForeignPath keyEq (renameForward (currentNameBijection (endpointRenaming inputs)) actor) tapeR right (projectEffectState @{nameEq} (actionBeforeState (atYieldOccurrence (stampedYield (snd (l3r48PairedOriginalYields pair position)))))) ->
  dependencies (componentDependencies component) = [] ->
  effectAmbient left = effectAmbient right ->
  bindings (effectTables left actor) = bindings (effectTables right (renameForward (currentNameBijection (endpointRenaming inputs)) actor)) ->
  (imageL : EffectState name key value world ** imageR : EffectState name key value world **
    ((runTraceEffectTransformation (TraceGenerator (IteratorForwardGenerator (l3r48IteratorStageAtYield (stampedYield (fst (l3r48PairedOriginalYields pair position)))))) left = Just imageL,
      L3R56ForeignPath keyEq actor tapeL imageL (projectEffectState @{nameEq} (actionAfterState (atYieldOccurrence (stampedYield (fst (l3r48PairedOriginalYields pair position))))))),
     (runTraceEffectTransformation (TraceGenerator (IteratorForwardGenerator (l3r48IteratorStageAtYield (stampedYield (snd (l3r48PairedOriginalYields pair position)))))) right = Just imageR,
      L3R56ForeignPath keyEq (renameForward (currentNameBijection (endpointRenaming inputs)) actor) tapeR imageR (projectEffectState @{nameEq} (actionAfterState (atYieldOccurrence (stampedYield (snd (l3r48PairedOriginalYields pair position))))))),
     effectAmbient imageL = effectAmbient imageR,
     bindings (effectTables imageL actor) = bindings (effectTables imageR (renameForward (currentNameBijection (endpointRenaming inputs)) actor))))
l3r58AtMatchedOffsetForward pair position = l3r58MatchedForward
  (stampedYield (fst (l3r48PairedOriginalYields pair position)))
  (stampedYield (snd (l3r48PairedOriginalYields pair position)))
