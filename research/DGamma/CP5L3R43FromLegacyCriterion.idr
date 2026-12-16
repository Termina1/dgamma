module DGamma.CP5L3R43FromLegacyCriterion

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22ProjectPairedScan
import DGamma.CP5L3R40RetireAtStamp
import DGamma.CP5L3R41GeneratedStaticCriterion
import DGamma.CP5L3R43BothClosingEquation
import DGamma.CP5L3R43FromLegacyRetire
import DGamma.CP5L3R43PairedParentReadback
import DGamma.CP5L3R43ParentAtBirth
import DGamma.CP5L3R43PortableStaticCriterion
import DGamma.CP5L3R43RetireAtStamp
import DGamma.CP5L3R43ToLegacyRetire
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce the portable criterion from the checked R41 one, with the
||| original literal births and both supplied input maps unchanged.
public export
0 l3r43FromLegacyCriterion :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {firstL, endL, firstR, endR : SystemState name key value world error} ->
  {tapeL : Transitions firstL endL} -> {tapeR : Transitions firstR endR} -> {actorL, actorR : name} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  L3R41GeneratedStaticCriterion inputs actorL actorR -> L3R43PortableStaticCriterion inputs actorL actorR
l3r43FromLegacyCriterion {nameEq} {tapeR} {actorL} {actorR} inputs alignedL alignedR old =
  case l3r43PairedParentReadback (endpointRenaming inputs)
    (l3r22ProjectPairedScan (generationTraceCorrespondence (generatedRegistrationTree inputs))) alignedL alignedR
    (originalBirthL old) (originalBirthR old) (currentBirthL old) (currentBirthR old) (mappedChildBirth old) of
      (readL ** readR ** Left image) => build readL readR image
      (readL ** readR ** Right closing) => build readL readR
        (fst (l3r43BothClosingEquation alignedL alignedR (originalBirthL old) (originalBirthR old) readL readR closing)
          (closingParentStamps old closing))
  where
    0 build : (readL : L3R43ParentAtBirth nameEq (originalBirthL old)) ->
      (readR : L3R43ParentAtBirth nameEq (originalBirthR old)) ->
      generationForward (generatedGenerationBijection inputs) (parentBirthStamp readL) = parentBirthStamp readR ->
      L3R43PortableStaticCriterion inputs actorL actorR
    build readL readR image = MkL3R43PortableStaticCriterion (initialBirthComponent old) (initialParentL old) (initialParentR old)
      (originalBirthL old) (originalBirthR old) (currentBirthL old) (currentBirthR old) (mappedChildBirth old)
      readL readR image
      (\left => replace {p = \stamp => L3R43RetireAtStamp nameEq tapeR stamp} (mappedChildBirth old)
        (l3r43FromLegacyRetire (retireToRight old (l3r43ToLegacyRetire left))))
      (\right => l3r43FromLegacyRetire (retireToLeft old (l3r43ToLegacyRetire
        (replace {p = \stamp => L3R43RetireAtStamp nameEq tapeR stamp} (sym (mappedChildBirth old)) right))))
