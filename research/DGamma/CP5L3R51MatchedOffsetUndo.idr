module DGamma.CP5L3R51MatchedOffsetUndo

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
import DGamma.CP5L3R49NativeOriginObservations
import DGamma.CP5L3R49PairedOriginObservations
import DGamma.CP5L3R50AnchorLocalInput
import DGamma.CP5L3R50AnchorOutcome
import DGamma.CP5L3R50ProjectAlignedAnchorUndo
import DGamma.CP5L3R51MatchedBoundaryObservations
import DGamma.CP5L3R51OriginalSpan
import DGamma.CP5L3R51OriginalSpanAtOffset
import DGamma.CP5L3R51OriginalSpanOutcome
import DGamma.Metatheory
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Compare exact captured inverses at a matched offset via each original's
||| produced prior own cut. Only the two cross-original readings are left
||| as inputs; the earlier cuts, frame classification and moves are derived.
public export
0 l3r51MatchedOffsetUndo :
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
  TraceIndependent name key world error value keyEq tapeL ->
  TraceIndependent name key world error value keyEq tapeR ->
  L3R51MatchedBoundaryObservations pair position ->
  (input : LocalState key value world (componentProvisions component)) ->
  LocalStateRuntimeRelated
    (stageInverse (nativeEvaluation (atYieldNative (stampedYield (fst (l3r48PairedOriginalYields pair position)))))
      (normalizeLocal @{keyEq} (componentProvisions component) input))
    (stageInverse (nativeEvaluation (atYieldNative (stampedYield (snd (l3r48PairedOriginalYields pair position)))))
      (normalizeLocal @{keyEq} (componentProvisions component) input))
l3r51MatchedOffsetUndo {nameEq} {keyEq} {inputs} {actor} {component} {viewL} {step} {rest}
    pair position independentL independentR observations =
  l3r50ProjectAlignedAnchorUndo nameEq keyEq actor (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
    component viewL (peerUndoView pair) step rest
    (projectEffectState @{nameEq} (originalAnchor (l3r51OriginalSpanAtOffset (leftOriginalUndo pair) position)))
    (projectEffectState @{nameEq} (originalAnchor (l3r51OriginalSpanAtOffset (rightOriginalUndo pair) position)))
    (stageInverse (nativeEvaluation (atYieldNative (stampedYield (fst (l3r48PairedOriginalYields pair position))))))
    (stageInverse (nativeEvaluation (atYieldNative (stampedYield (snd (l3r48PairedOriginalYields pair position))))))
    (sameBoundaryCapability observations) (sameBoundaryLocalInput observations)
    (l3r51OriginalSpanOutcome (fst (l3r48PairedOriginalYields pair position)) (fst (l3r49PairedOriginObservations pair position)) independentL
      (nativeOpening (leftOriginalUndo pair)) (l3r51OriginalSpanAtOffset (leftOriginalUndo pair) position))
    (l3r51OriginalSpanOutcome (snd (l3r48PairedOriginalYields pair position)) (snd (l3r49PairedOriginObservations pair position)) independentR
      (nativeOpening (rightOriginalUndo pair)) (l3r51OriginalSpanAtOffset (rightOriginalUndo pair) position))
