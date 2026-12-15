module DGamma.CP5L3R27BackwardChildfulCutPeer

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R18ChosenEndpoint
import DGamma.CP5L3R18ClosingRow
import DGamma.CP5L3R22PairedNativeScan
import DGamma.CP5L3R22ProjectPairedScan
import DGamma.CP5L3R23ClosingCut
import DGamma.CP5L3R26ClosingRowFromCut
import DGamma.CP5L3R27BackwardClosingPeer
import DGamma.CP5L3R27OrdinaryStaticFields
import DGamma.CP5L3R27RejectChildfulVestigial
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Compose the backward necessity theorem with the actual R26 right
||| closing-cut producer and the checked child-based vestigial rejection.
public export
0 l3r27BackwardChildfulCutPeer :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  GeneratedOrchestrationMatched name key world error value nameEq left right (generatedGenerationBijection inputs) ->
  AlignedTransitions name key world error value nameEq keyEq left ->
  AlignedTransitions name key world error value nameEq keyEq right ->
  (result : L3R18ChosenEndpoint nameEq keyEq inputs) ->
  {actor, birthParent : name} -> {stamp : RegistrationGeneration name} ->
  (birth : CurrentGenerationBirth name key world error value right actor stamp) ->
  L3R23ClosingCut nameEq right actor birthParent (currentBirthComponent birth) (generationBirthOrdinal stamp) ->
  lookupCurrentGeneration @{nameEq} actor (rightFinalGenerations (generatedRegistrationTree inputs)) = Just stamp ->
  (child : name) -> (childCell : Fiber name key value world error) ->
  lookupFiber @{nameEq} child (registry finalR) = Just childCell -> fiberParent childCell = ChildOf actor ->
  (own : L3R18ClosingRow nameEq (rightFinalGenerations (generatedRegistrationTree inputs))
    (rightDeletedGenerations (generatedRegistrationTree inputs)) finalR actor **
    (ordinal own = generationBirthOrdinal stamp,
     (other : L3R18ClosingRow nameEq (leftFinalGenerations (generatedRegistrationTree inputs))
       (leftDeletedGenerations (generatedRegistrationTree inputs)) finalL (renameBackward (chosen result) actor) **
       (FiberRelatedBy (chosen result) (cell other) (cell own), fiberComponent (cell other) = fiberComponent (cell own)))))
l3r27BackwardChildfulCutPeer inputs a9 alignedL alignedR result {actor} birth cut current child childCell childFound parentField =
  case l3r26ClosingRowFromCut (nativeRight (l3r22ProjectPairedScan (generationTraceCorrespondence (generatedRegistrationTree inputs))))
    alignedR birth cut current of
      (row ** exact) => case l3r27BackwardClosingPeer inputs a9 alignedL alignedR result actor row
        (l3r27RejectChildfulVestigial child childCell childFound parentField) of
          (other ** ordinary) => (row ** (exact, (other ** (ordinary, fst (l3r27OrdinaryStaticFields ordinary)))))
