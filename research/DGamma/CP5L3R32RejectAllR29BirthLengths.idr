module DGamma.CP5L3R32RejectAllR29BirthLengths

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R11CrossedOneNotVestigial
import DGamma.CP5L3R28LeftOne
import DGamma.CP5L3R28RightReach
import DGamma.CP5L3R30InputRosters
import DGamma.CP5L3R30RightLiveNames
import DGamma.CP5L3R32BirthLengthAt
import DGamma.CP5L3R32BirthLengthDemand
import DGamma.CP5L3R32FixedBirthLengths
import DGamma.CP5L3R32LocatedGeneratedBirth
import DGamma.CP5L3R32RejectShortPeer
import DGamma.CP5L3R32RightRootNotGenerated
import DGamma.Metatheory
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Exclude the whole new premise for every supplied CP3 input on R29's
||| actual 19/21 pair, at the exact original refuting dictionaries.
public export
0 l3r32RejectAllR29BirthLengths :
  (inputs : SameOrchestrationModuloGenerated (the (DecEq Nat) %search) (the (DecEq Void) %search)
    (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd l3r28RightReach))) ->
  Not (L3R32FixedBirthLengths inputs)
l3r32RejectAllR29BirthLengths inputs lengths = case l3r30InputRosters inputs of
  (leftLive, rightLive) => case l3r28LeftOne of
    (cell ** (found, generated, _)) => exhaust
      (renameForward (currentNameBijection (endpointRenaming inputs)) 1) rightLive
      (forwardBirthLengths lengths 1 (MkRegistrationGeneration 1 2)
        (cong (lookupCurrentGeneration @{the (DecEq Nat) %search} 1) leftLive)
        cell found 0 generated (l3r11CrossedOneNotVestigial False))
  where
    0 rejectRoot : {current : GenerationEnvironment Nat} -> {image : Nat} ->
      L3R32BirthLengthAt Nat Void Unit Void (const Unit) (the (DecEq Nat) %search)
        (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd l3r28RightReach))
        current 1 image (MkRegistrationGeneration 1 2) ->
      lookupCurrentGeneration @{the (DecEq Nat) %search} image current = Just (MkRegistrationGeneration 0 0) -> Void
    rejectRoot (MkL3R32BirthLengthAt _ stamp stampFound birth _) rootFound =
      case justInjective (trans (sym stampFound) rootFound) of
        Refl => l3r32RightRootNotGenerated {later = [ORemove 3, ORemove 1]}
          (DPair.snd (DPair.snd l3r28RightReach)) birth

    0 exhaust : {current : GenerationEnvironment Nat} -> (image : Nat) ->
      current = [(0, MkRegistrationGeneration 0 0), (2, MkRegistrationGeneration 2 4)] ->
      L3R32BirthLengthAt Nat Void Unit Void (const Unit) (the (DecEq Nat) %search)
        (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd l3r28RightReach))
        current 1 image (MkRegistrationGeneration 1 2) -> Void
    exhaust {current} image roster paired = case l3r30RightLiveNames image
      (trans (sym (cong (lookupCurrentGeneration @{the (DecEq Nat) %search} image) roster))
        (peerStampCurrent paired)) of
      Left root => rejectRoot paired
        (trans (cong (\n => lookupCurrentGeneration @{the (DecEq Nat) %search} n current) root)
          (cong (lookupCurrentGeneration @{the (DecEq Nat) %search} 0) roster))
      Right short => l3r32RejectShortPeer {later = [ORemove 3, ORemove 1]}
        (DPair.snd (DPair.snd l3r28RightReach)) paired
        (trans (cong (\n => lookupCurrentGeneration @{the (DecEq Nat) %search} n current) short)
          (cong (lookupCurrentGeneration @{the (DecEq Nat) %search} 2) roster))
