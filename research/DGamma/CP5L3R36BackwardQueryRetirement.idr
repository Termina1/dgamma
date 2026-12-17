module DGamma.CP5L3R36BackwardQueryRetirement

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R17FrameGeneratedBirth
import DGamma.CP5L3R18FixedBirthEvidence
import DGamma.CP5L3R18MatchedResidentBirth
import DGamma.CP5L3R18ResidentBirth
import DGamma.CP5L3R36BackwardResidentImage
import DGamma.CP5L3R36ReadRetirementAtOriginal
import DGamma.CP5L3R36RetirementBitsAligned
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| The queried generated row and its actual resident peer have the same
||| retired bit at the CP3 input's supplied backward name image, under A9.
||| No endpoint relation is queried, and no retired bit is a premise.
public export
0 l3r36BackwardQueryRetirement :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {first, endL, endR : SystemState Nat Void (const Unit) Unit Void} ->
  {tapeL : Transitions first endL} -> {tapeR : Transitions first endR} ->
  {protocol : RegistrationProtocol Void (const Unit) Unit Void} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  (births : L3R18FixedBirthEvidence protocol inputs) ->
  GeneratedOrchestrationMatched Nat Void Unit Void (const Unit) nameEq tapeL tapeR (generatedGenerationBijection inputs) ->
  (actor, site, parent : Nat) -> (cell : Fiber Nat Void (const Unit) Unit Void) ->
  lookupCurrentGeneration @{nameEq} actor (rightFinalGenerations (generatedRegistrationTree inputs)) =
    Just (MkRegistrationGeneration actor site) ->
  lookupFiber @{nameEq} actor (registry endR) = Just cell -> fiberParent cell = ChildOf parent ->
  Not (VestigialEndpointGeneration Nat Void Unit Void (const Unit) nameEq keyEq
    (rightFinalGenerations (generatedRegistrationTree inputs))
    (rightDeletedGenerations (generatedRegistrationTree inputs)) actor endR) ->
  map (retired {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void})
    (lookupFiber @{nameEq} actor (registry endR)) =
  map (retired {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void})
    (lookupFiber @{nameEq} (renameBackward (currentNameBijection (endpointRenaming inputs)) actor) (registry endL))
l3r36BackwardQueryRetirement inputs births a9 actor site parent cell atStamp found generated nonVestigial =
  case l3r36BackwardResidentImage inputs births actor site parent cell atStamp found generated nonVestigial of
    (paired ** preimage) => case l3r17FrameGeneratedBirth (nativeBirth (rightResident paired)) (unbroken (rightResident paired)) of
      (peer ** (peerFound, _, _)) => trans (cong (map retired) found)
        (trans (cong Just (sym (l3r36RetirementBitsAligned a9
          (l3r36ReadRetirementAtOriginal (exactLeft births) (rightResident paired) peer peerFound)
          (l3r36ReadRetirementAtOriginal (exactRight births) (leftResident paired) cell found)
          (trans (cong (generationForward (generatedGenerationBijection inputs)) (sym preimage))
            (generationRightInverse (generatedGenerationBijection inputs) (MkRegistrationGeneration actor site))) preimage)))
          (sym (cong (map retired) peerFound)))
