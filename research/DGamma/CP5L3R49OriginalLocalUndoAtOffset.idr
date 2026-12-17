module DGamma.CP5L3R49OriginalLocalUndoAtOffset

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionSelectedForeignLifecycleAdvanceOutcome
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48OpeningGeneration
import DGamma.CP5L3R48OriginalUndo
import DGamma.CP5L3R48OriginalStageComparisonObligation
import DGamma.CP5L3R48OriginalUndoPair
import DGamma.CP5L3R48PairedOriginalYields
import DGamma.CP5L3R48ProgramOffset
import DGamma.CP5L3R48StageYield
import DGamma.CP5L3R48StampedYield
import Decidable.Equality

%default total
%unbound_implicits off

||| Specialize C16 at exactly the two native yields of the supplied
||| position. The common frame is for applying the captured inverses only:
||| neither forward callback is re-executed, and the right occurrence was
||| observed at the actual forward image of the left actor.
public export
0 l3r49OriginalLocalUndoAtOffset :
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
  L3R48OriginalStageComparisonObligation pair ->
  (position : L3R48ProgramOffset (componentProgram component) offset step rest) ->
  (input : LocalState key value world (componentProvisions component)) ->
  LocalStateRuntimeRelated
    (stageInverse (nativeEvaluation (atYieldNative (stampedYield (fst (l3r48PairedOriginalYields pair position)))))
      (normalizeLocal @{keyEq} (componentProvisions component) input))
    (stageInverse (nativeEvaluation (atYieldNative (stampedYield (snd (l3r48PairedOriginalYields pair position)))))
      (normalizeLocal @{keyEq} (componentProvisions component) input))
l3r49OriginalLocalUndoAtOffset {nameEq} {keyEq} {actor} {component} {step} {rest} {offset} pair compareStage position input =
  yieldedMapsGiveLocalUndoRuntimeRelated nameEq keyEq actor (componentProvisions component)
    (stageInverse (nativeEvaluation (atYieldNative (stampedYield (fst (l3r48PairedOriginalYields pair position))))))
    (stageInverse (nativeEvaluation (atYieldNative (stampedYield (snd (l3r48PairedOriginalYields pair position))))))
    (compareStage step rest offset position) input
