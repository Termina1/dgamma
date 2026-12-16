module DGamma.CP5L3R49PairedOriginObservations

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionFrameCore
import DGamma.CP5L3R48IteratorOutcomeAtOrigin
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48OpeningGeneration
import DGamma.CP5L3R48OriginalUndo
import DGamma.CP5L3R48OriginalUndoPair
import DGamma.CP5L3R48PairedOriginalYields
import DGamma.CP5L3R48ProgramOffset
import DGamma.CP5L3R48StageYield
import DGamma.CP5L3R48StampedYield
import DGamma.CP5L3R49NativeOriginObservations
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Read both actual projections at the exact same program offset. The
||| right observation uses the supplied forward actor image. This compares
||| neither the two observed capabilities nor the two local inputs.
public export
0 l3r49PairedOriginObservations :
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
  ( L3R49NativeOriginObservations (fst (l3r48PairedOriginalYields pair position)),
    L3R49NativeOriginObservations (snd (l3r48PairedOriginalYields pair position)) )
l3r49PairedOriginObservations {name} {key} {world} {error} {value} {nameEq} {keyEq} {component} {step} {rest} pair position =
  (readOne (fst (l3r48PairedOriginalYields pair position)), readOne (snd (l3r48PairedOriginalYields pair position)))
  where
    0 readOne : {who : name} -> {first, finalState : SystemState name key value world error} ->
      {tape : Transitions first finalState} -> {view : View name (dependencies (componentDependencies component))} ->
      {stamp : RegistrationGeneration name} ->
      (stamped : L3R48StampedYield nameEq keyEq who tape component view step rest stamp) ->
      L3R49NativeOriginObservations stamped
    readOne {who} {view} stamped = MkL3R49NativeOriginObservations
      (trans (resolveEffectValuesProjected nameEq keyEq (dependencies (componentDependencies component)) view
        (actionBeforeState (atYieldOccurrence (stampedYield stamped))))
        (stageCapabilityRead (nativeEvaluation (atYieldNative (stampedYield stamped)))))
      (cong (MkLocalState (worldState (actionBeforeState (atYieldOccurrence (stampedYield stamped)))))
        (cong (restrictOwnedPreservingOrder @{keyEq} (componentProvisions component))
          (projectedActorTable nameEq who (actionBeforeState (atYieldOccurrence (stampedYield stamped)))
            (MkFiber component (nativeParent (atYieldNative (stampedYield stamped))) (nativeBit (atYieldNative (stampedYield stamped)))
              (nativeTable (atYieldNative (stampedYield stamped))) (Reloading (step :: rest) (atYieldPriorUndo (stampedYield stamped)) view))
            (nativeSource (atYieldNative (stampedYield stamped))))))
      (l3r48IteratorOutcomeAtOrigin (stampedYield stamped))
