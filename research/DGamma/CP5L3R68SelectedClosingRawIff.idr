module DGamma.CP5L3R68SelectedClosingRawIff

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22PairedNativeScan
import DGamma.CP5L3R22ProjectPairedScan
import DGamma.CP5L3R23ClosingCut
import DGamma.CP5L3R39ClosingParentCase
import DGamma.CP5L3R39ClosingParentCriterion
import DGamma.CP5L3R67SelectedBirths
import DGamma.CP5L3R68EqualClosingParentRead
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| At the two exact selected closing cuts, the historical equation is
||| equivalent to either raw coordinate of the observed parents. This does
||| not derive a raw coordinate from the correspondence alone.
public export
0 l3r68SelectedClosingRawIff :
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
  ((generationForward (generatedGenerationBijection inputs) (activationParentGeneration (deletedActivation (closureAtBirth cutL))) =
      activationParentGeneration (deletedActivation (closureAtBirth cutR)) ->
    (renameForward (currentNameBijection (endpointRenaming inputs)) (selectedParentL births) = selectedParentR births,
     renameBackward (currentNameBijection (endpointRenaming inputs)) (selectedParentR births) = selectedParentL births)),
   (renameForward (currentNameBijection (endpointRenaming inputs)) (selectedParentL births) = selectedParentR births ->
    generationForward (generatedGenerationBijection inputs) (activationParentGeneration (deletedActivation (closureAtBirth cutL))) =
      activationParentGeneration (deletedActivation (closureAtBirth cutR))),
   (renameBackward (currentNameBijection (endpointRenaming inputs)) (selectedParentR births) = selectedParentL births ->
    generationForward (generatedGenerationBijection inputs) (activationParentGeneration (deletedActivation (closureAtBirth cutL))) =
      activationParentGeneration (deletedActivation (closureAtBirth cutR))))
l3r68SelectedClosingRawIff inputs alignedL alignedR births cutL cutR =
  case l3r22ProjectPairedScan (generationTraceCorrespondence (generatedRegistrationTree inputs)) of
    scans => case l3r39ClosingParentCriterion (endpointRenaming inputs) scans alignedL alignedR cutL cutR
      (selectedCurrentL births) (selectedCurrentR births) of
        checked => case (l3r68EqualClosingParentRead (nativeLeft scans) alignedL (selectedCurrentL births) cutL (closingL checked),
                         l3r68EqualClosingParentRead (nativeRight scans) alignedR (selectedCurrentR births) cutR (closingR checked)) of
          (sameL, sameR) =>
            (\image => closingParentCoordinates checked
              (trans (cong (generationForward (generatedGenerationBijection inputs)) (sym sameL)) (trans image sameR)),
             \forward => trans (cong (generationForward (generatedGenerationBijection inputs)) sameL)
               (trans (closingParentNecessaryForward checked forward) (sym sameR)),
             \backward => trans (cong (generationForward (generatedGenerationBijection inputs)) sameL)
               (trans (closingParentNecessaryBackward checked backward) (sym sameR)))
