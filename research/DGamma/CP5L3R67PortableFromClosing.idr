module DGamma.CP5L3R67PortableFromClosing

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22ProjectPairedScan
import DGamma.CP5L3R37BilateralControls
import DGamma.CP5L3R39ClosingParentCase
import DGamma.CP5L3R43BothClosingEquation
import DGamma.CP5L3R43PairedParentReadback
import DGamma.CP5L3R43ParentAtBirth
import DGamma.CP5L3R43PortableStaticCriterion
import DGamma.CP5L3R67AtClosingBirths
import DGamma.CP5L3R67RetireAtSelectedStamps
import DGamma.CP5L3R67SelectedBirths
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the checked scanner split: an actual retained match supplies its
||| parent equation, mixed classifications are impossible, and only two
||| closing births use the historical residual. Retire transfers are local.
public export
0 l3r67PortableFromClosing :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  L3R37BilateralControls nameEq tapeL tapeR (generatedGenerationBijection inputs) ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  {actorL, actorR : name} -> (births : L3R67SelectedBirths inputs actorL actorR) ->
  L3R67AtClosingBirths births -> L3R43PortableStaticCriterion inputs actorL actorR
l3r67PortableFromClosing inputs controls alignedL alignedR births residue =
  case l3r43PairedParentReadback (endpointRenaming inputs)
    (l3r22ProjectPairedScan (generationTraceCorrespondence (generatedRegistrationTree inputs))) alignedL alignedR
    (selectedBirthL births) (selectedBirthR births) (selectedCurrentL births) (selectedCurrentR births)
    (selectedChildImage births) of
      (readL ** readR ** Left equation) => assemble readL readR equation
      (readL ** readR ** Right closing) => assemble readL readR
        (fst (l3r43BothClosingEquation alignedL alignedR (selectedBirthL births) (selectedBirthR births) readL readR closing)
          (residue (closingL closing) (closingR closing)))
  where
    0 assemble : (readL : L3R43ParentAtBirth nameEq (selectedBirthL births)) ->
      (readR : L3R43ParentAtBirth nameEq (selectedBirthR births)) ->
      generationForward (generatedGenerationBijection inputs) (parentBirthStamp readL) = parentBirthStamp readR ->
      L3R43PortableStaticCriterion inputs actorL actorR
    assemble readL readR equation =
      case l3r67RetireAtSelectedStamps controls (registrationGeneration (selectedBirthL births))
        (registrationGeneration (selectedBirthR births)) (selectedChildImage births) of
          (forward, backward) => MkL3R43PortableStaticCriterion (selectedComponent births)
            (selectedParentL births) (selectedParentR births) (selectedBirthL births) (selectedBirthR births)
            (selectedCurrentL births) (selectedCurrentR births) (selectedChildImage births) readL readR equation forward backward
