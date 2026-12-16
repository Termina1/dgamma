module DGamma.CP5L3R49OriginalAccumulatorAgreement

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48OpeningGeneration
import DGamma.CP5L3R48OriginalStageComparisonObligation
import DGamma.CP5L3R48OriginalUndo
import DGamma.CP5L3R48OriginalUndoPair
import DGamma.CP5L3R48OriginalYieldAtOffset
import DGamma.CP5L3R48PairedOriginalYields
import DGamma.CP5L3R48ProgramOffset
import DGamma.CP5L3R48StageYield
import DGamma.CP5L3R48StampedYield
import DGamma.CP5L3R49FoldSpineUndo
import DGamma.CP5L3R49OriginalLocalUndoAtOffset
import DGamma.CP5L3R49SpineInverseAt
import DGamma.CP5L3R49SpineInverseReadback
import DGamma.CP5L3R49StampedInverseReadback
import Decidable.Equality

%default total
%unbound_implicits off

||| Conditional on C16 at exactly the actual matched offset witnesses,
||| the two original Begin/id-to-Active spines prove runtime agreement of
||| the exact stored accumulators at both endpoint indices.
public export
0 l3r49OriginalAccumulatorAgreement :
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
  L3R48OriginalStageComparisonObligation pair -> AccumulatorRelated undoL (peerStoredUndo pair)
l3r49OriginalAccumulatorAgreement {name} {key} {world} {error} {value} {nameEq} {keyEq} {component} pair compareStage =
  l3r49FoldSpineUndo (componentProgram component)
    (originalUndoSpine (leftOriginalUndo pair)) (originalUndoSpine (rightOriginalUndo pair))
    localStateRuntimeReflexive
    (\position, input =>
      carry (normalizeLocal @{keyEq} (componentProvisions component) input)
        (trans (l3r49StampedInverseReadback (leftOriginalUndo pair) position)
          (l3r49SpineInverseReadback (originalUndoSpine (leftOriginalUndo pair)) position))
        (trans (l3r49StampedInverseReadback (rightOriginalUndo pair) position)
          (l3r49SpineInverseReadback (originalUndoSpine (rightOriginalUndo pair)) position))
        (l3r49OriginalLocalUndoAtOffset pair compareStage position input))
  where
    0 carry : {localInput : Type} ->
      {beforeL, beforeR, afterL, afterR : localInput -> LocalState key value world (componentProvisions component)} ->
      (at : localInput) -> beforeL = afterL -> beforeR = afterR ->
      LocalStateRuntimeRelated (beforeL at) (beforeR at) -> LocalStateRuntimeRelated (afterL at) (afterR at)
    carry _ Refl Refl related = related
