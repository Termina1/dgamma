module DGamma.CP5L3R32RejectR16CrossedBirthLengths

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R11CrossedOneNotVestigial
import DGamma.CP5L3R11CrossedRegistrationLive
import DGamma.CP5L3R12CrossedSameInputs
import DGamma.CP5L3R28LeftOne
import DGamma.CP5L3R32BirthLengthAt
import DGamma.CP5L3R32BirthLengthDemand
import DGamma.CP5L3R32FixedBirthLengths
import DGamma.CP5L3R32RejectShortPeer
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Exclude the exact CP3 input used in R16, without a hypothetical endpoint.
public export
0 l3r32RejectR16CrossedBirthLengths :
  Not (L3R32FixedBirthLengths (DPair.fst (l3r12CrossedSameInputs False True)))
l3r32RejectR16CrossedBirthLengths = observe (l3r12CrossedSameInputs False True)
  where
    0 observe :
      (seen : (inputs : SameOrchestrationModuloGenerated (the (DecEq Nat) %search) (the (DecEq Void) %search)
        (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd (l3r7FixtureReach True))) **
        (generatedGenerationBijection inputs = snd l3r7SiblingRenamings,
         currentNameBijection (endpointRenaming inputs) = fst l3r7SiblingRenamings))) ->
      Not (L3R32FixedBirthLengths (DPair.fst seen))
    observe (inputs ** (_, fixed)) lengths =
      case l3r11CrossedRegistrationLive False True (generatedRegistrationTree inputs) of
        (leftLive, rightLive) => case l3r28LeftOne of
          (cell ** (found, generated, _)) => l3r32RejectShortPeer {later = []}
            (DPair.snd (DPair.snd (l3r7FixtureReach True)))
            (forwardBirthLengths lengths 1 (MkRegistrationGeneration 1 2)
              (cong (lookupCurrentGeneration @{the (DecEq Nat) %search} 1) leftLive)
              cell found 0 generated (l3r11CrossedOneNotVestigial False))
            (trans (cong (\n => lookupCurrentGeneration @{the (DecEq Nat) %search} n
              (rightFinalGenerations (generatedRegistrationTree inputs)))
              (cong (\renaming => renameForward renaming 1) fixed))
              (cong (lookupCurrentGeneration @{the (DecEq Nat) %search} 2) rightLive))
