module DGamma.CP5L3R50OriginalStoredUndoFromAnchors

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
import DGamma.CP5L3R49FoldSpineUndo
import DGamma.CP5L3R49PairedOriginObservations
import DGamma.CP5L3R49SpineInverseAt
import DGamma.CP5L3R49SpineInverseReadback
import DGamma.CP5L3R49StampedInverseReadback
import DGamma.CP5L3R50OffsetAnchors
import DGamma.CP5L3R50StampedOffsetLocalUndo
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Given witnessed itineraries and matching anchor observations at each
||| actual paired offset, fold the exact installed inverses in program order.
||| The two physical occurrences and both stored Active lookups stay those
||| of the originals. No origin equality or pre-compared undo is an input.
public export
0 l3r50OriginalStoredUndoFromAnchors :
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
  TraceIndependent name key world error value keyEq tapeL ->
  TraceIndependent name key world error value keyEq tapeR ->
  ((step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)) ->
    (rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))) ->
    (offset : Nat) -> (position : L3R48ProgramOffset (componentProgram component) offset step rest) ->
    L3R50OffsetAnchors (fst (l3r48PairedOriginalYields pair position)) (snd (l3r48PairedOriginalYields pair position))) ->
  AccumulatorRelated undoL (peerStoredUndo pair)
l3r50OriginalStoredUndoFromAnchors {key} {world} {error} {value} {keyEq} {component}
    pair independenceL independenceR allAnchors =
  l3r49FoldSpineUndo (componentProgram component)
    (originalUndoSpine (leftOriginalUndo pair)) (originalUndoSpine (rightOriginalUndo pair))
    localStateRuntimeReflexive atStep
  where
    0 carry : {localInput : Type} ->
      {beforeL, beforeR, afterL, afterR : localInput -> LocalState key value world (componentProvisions component)} ->
      (at : localInput) -> beforeL = afterL -> beforeR = afterR ->
      LocalStateRuntimeRelated (beforeL at) (beforeR at) -> LocalStateRuntimeRelated (afterL at) (afterR at)
    carry _ Refl Refl related = related

    0 atStep :
      {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
      {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
      {offset : Nat} -> (position : L3R48ProgramOffset (componentProgram component) offset step rest) ->
      (input : LocalState key value world (componentProvisions component)) ->
      LocalStateRuntimeRelated
        (l3r49SpineInverseAt (originalUndoSpine (leftOriginalUndo pair)) position
          (normalizeLocal @{keyEq} (componentProvisions component) input))
        (l3r49SpineInverseAt (originalUndoSpine (rightOriginalUndo pair)) position
          (normalizeLocal @{keyEq} (componentProvisions component) input))
    atStep {step} {rest} {offset} position input =
      carry (normalizeLocal @{keyEq} (componentProvisions component) input)
        (trans (l3r49StampedInverseReadback (leftOriginalUndo pair) position)
          (l3r49SpineInverseReadback (originalUndoSpine (leftOriginalUndo pair)) position))
        (trans (l3r49StampedInverseReadback (rightOriginalUndo pair) position)
          (l3r49SpineInverseReadback (originalUndoSpine (rightOriginalUndo pair)) position))
        (l3r50StampedOffsetLocalUndo
          (fst (l3r48PairedOriginalYields pair position)) (snd (l3r48PairedOriginalYields pair position))
          (fst (l3r49PairedOriginObservations pair position)) (snd (l3r49PairedOriginObservations pair position))
          independenceL independenceR (allAnchors step rest offset position) input)
