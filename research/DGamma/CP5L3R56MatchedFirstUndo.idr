module DGamma.CP5L3R56MatchedFirstUndo

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48OpeningGeneration
import DGamma.CP5L3R48OriginalUndo
import DGamma.CP5L3R48OriginalUndoPair
import DGamma.CP5L3R48OriginalYieldAtOffset
import DGamma.CP5L3R48PairedOriginalYields
import DGamma.CP5L3R48ProgramOffset
import DGamma.CP5L3R48StageYield
import DGamma.CP5L3R48StampedYield
import DGamma.CP5L3R50AnchorOutcome
import DGamma.CP5L3R50ProjectAlignedAnchorUndo
import DGamma.CP5L3R56EmptyOriginCapability
import DGamma.CP5L3R56EmptyOriginLocalInput
import DGamma.CP5L3R56FirstOriginalOutcome
import DGamma.Metatheory
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| The first two captured local inverses agree on any normalized input.
||| Each original is compared to the same initial projection in its own
||| actor frame. No physical boundary world or callback-output law is used.
public export
0 l3r56MatchedFirstUndo :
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
  (pair : L3R48OriginalUndoPair inputs actor component parentL bitL tableL undoL viewL) ->
  (position : L3R48ProgramOffset (componentProgram component) Z step rest) ->
  TraceIndependent name key world error value keyEq tapeL ->
  TraceIndependent name key world error value keyEq tapeR ->
  (0 empty : bindings (registry initial) = []) ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  (input : LocalState key value world (componentProvisions component)) ->
  LocalStateRuntimeRelated
    (stageInverse (nativeEvaluation (atYieldNative (stampedYield (fst (l3r48PairedOriginalYields pair position)))))
      (normalizeLocal @{keyEq} (componentProvisions component) input))
    (stageInverse (nativeEvaluation (atYieldNative (stampedYield (snd (l3r48PairedOriginalYields pair position)))))
      (normalizeLocal @{keyEq} (componentProvisions component) input))
l3r56MatchedFirstUndo {nameEq} {keyEq} {initial} {inputs} {actor} {component} {viewL} {step} {rest}
    pair position independentL independentR empty alignedL alignedR =
  l3r50ProjectAlignedAnchorUndo nameEq keyEq actor (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
    component viewL (peerUndoView pair) step rest (projectEffectState @{nameEq} initial) (projectEffectState @{nameEq} initial)
    (stageInverse (nativeEvaluation (atYieldNative (stampedYield (fst (l3r48PairedOriginalYields pair position))))))
    (stageInverse (nativeEvaluation (atYieldNative (stampedYield (snd (l3r48PairedOriginalYields pair position))))))
    (l3r56EmptyOriginCapability nameEq keyEq viewL (peerUndoView pair) initial empty)
    (l3r56EmptyOriginLocalInput nameEq keyEq (componentProvisions component)
      actor (renameForward (currentNameBijection (endpointRenaming inputs)) actor) initial empty)
    (l3r56FirstOriginalOutcome (leftOriginalUndo pair) position empty alignedL independentL)
    (l3r56FirstOriginalOutcome (rightOriginalUndo pair) position empty alignedR independentR)
