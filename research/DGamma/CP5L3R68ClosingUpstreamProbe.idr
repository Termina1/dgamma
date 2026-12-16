module DGamma.CP5L3R68ClosingUpstreamProbe

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R22PairedNativeScan
import DGamma.CP5L3R22ProjectPairedScan
import DGamma.CP5L3R23ClosingCut
import DGamma.CP5L3R67SelectedBirths
import DGamma.CP5L3R68ObservedClosingParentBirth
import DGamma.CP5L3R68RetainedBirthImage
import DGamma.CP5L3R68RootBirthImage
import DGamma.CP5L3R68UpstreamImage
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow both observed parent generations to physical original births.
||| From the left birth, actually follow its root slot or retained match
||| when present. Its native image and the observed right birth are returned
||| separately: the probe does not equate them or look for another host.
public export
0 l3r68ClosingUpstreamProbe :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  {actorL, actorR : name} -> (births : L3R67SelectedBirths inputs actorL actorR) ->
  (cutL : L3R23ClosingCut nameEq tapeL actorL (selectedParentL births)
    (selectedComponent births) (registrationOrdinal (selectedBirthL births))) ->
  (cutR : L3R23ClosingCut nameEq tapeR actorR (selectedParentR births)
    (selectedComponent births) (registrationOrdinal (selectedBirthR births))) ->
  (observedL : CurrentGenerationBirth name key world error value tapeL (selectedParentL births)
    (activationParentGeneration (deletedActivation (closureAtBirth cutL))) **
    (CurrentGenerationBirth name key world error value tapeR (selectedParentR births)
      (activationParentGeneration (deletedActivation (closureAtBirth cutR))),
     L3R68UpstreamImage nameEq (generatedGenerationBijection inputs) tapeR observedL))
l3r68ClosingUpstreamProbe inputs alignedL alignedR births cutL cutR =
  case l3r22ProjectPairedScan (generationTraceCorrespondence (generatedRegistrationTree inputs)) of
    scans => case l3r68ObservedClosingParentBirth (nativeLeft scans) alignedL cutL (selectedCurrentL births) of
      observedL => (observedL **
        (l3r68ObservedClosingParentBirth (nativeRight scans) alignedR cutR (selectedCurrentR births),
         classify scans observedL (currentBirthParent observedL) Refl))
  where
    0 classify : L3R22PairedNativeScan nameEq (generatedGenerationBijection inputs) Z emptyRegistrationIndex
        tapeL (leftFinalIndex (generatedRegistrationTree inputs)) Z emptyRegistrationIndex tapeR
        (rightFinalIndex (generatedRegistrationTree inputs)) [] [] ->
      (observed : CurrentGenerationBirth name key world error value tapeL (selectedParentL births)
        (activationParentGeneration (deletedActivation (closureAtBirth cutL)))) ->
      (role : Parent name) -> currentBirthParent observed = role ->
      L3R68UpstreamImage nameEq (generatedGenerationBijection inputs) tapeR observed
    classify _ observed Root rooted = case l3r68RootBirthImage (externalRootGenerationsCoupled inputs) observed rooted of
      (peer ** mapped) => L3R68RootImage rooted peer mapped
    classify scans observed (ChildOf ancestor) generated =
      case l3r68RetainedBirthImage {nameEq} {keyEq} {tree = generatedRegistrationTree inputs} scans observed generated of
        Left closed => L3R68ClosingSource ancestor generated closed
        Right (eventL ** eventR ** (physicalL, physicalR, exact, matched)) =>
          L3R68RetainedImage eventL eventR physicalL physicalR exact matched
