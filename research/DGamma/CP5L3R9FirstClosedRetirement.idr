module DGamma.CP5L3R9FirstClosedRetirement

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5L3R8RetirementFromOwnSuffix
import DGamma.CP5L3R9FirstRetirement
import DGamma.CP5L3R9ScanRetirementOrdinal
import DGamma.CP5RawClosingRankSpike
import DGamma.Metatheory
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Native closed-birth provenance rules out an empty scan, without making
||| the provenance's selected occurrence itself a minimum by assumption.
export
0 l3r9FirstClosedRetirement :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, finalState : SystemState name key value world error} ->
  (tape : Transitions initial finalState) ->
  (premises : CanonicalizationPremises name key world error value protocol nameEq keyEq tape) ->
  {stamp : RegistrationGeneration name} ->
  (closed : DeletedGenerationClassification name key world error value nameEq tape stamp) ->
  L3R9FirstRetirement (generationName stamp) (S (generationBirthOrdinal stamp)) tape
l3r9FirstClosedRetirement {name} {key} {world} {error} {value}
  nameEq keyEq protocol tape premises {stamp} closed =
  case l3r9ScanRetirementOrdinal nameEq (generationName stamp) (S (generationBirthOrdinal stamp)) tape of
    Right first => first
    Left absent => case l3r8RetirementFromOwnSuffix nameEq keyEq protocol tape premises closed of
      (retirement ** afterBirth) => void (absent (locatedActionOrdinal retirement) afterBirth
        (rawClosingActionAtLocated name key world error value tape (ORetire (generationName stamp)) retirement))
