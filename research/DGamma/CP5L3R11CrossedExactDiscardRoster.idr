module DGamma.CP5L3R11CrossedExactDiscardRoster

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R6AcceptedDiscardSides
import DGamma.CP5L3R6DiscardSideScan
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R10OriginalWithdrawnBirth
import DGamma.CP5L3R11CrossedOnlyNativeDiscards
import DGamma.CP5L3R11CrossedScannerSiteCoverage
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Membership in either supplied scanner's discarded list is exactly the
||| finite native birth roster. This is a set statement, not list-order or
||| proof-token equality, and does not construct an accepted scanner.
public export
0 l3r11CrossedExactDiscardRoster : (sideL, sideR : Bool) ->
  (mapping : RegistrationGenerationBijection Nat) -> {indexL, indexR : RegistrationIndexState Nat} ->
  RegistrationTraceCorrespondence (the (DecEq Nat) %search) mapping
    0 (the (RegistrationIndexState Nat) DGamma.CP3.emptyRegistrationIndex)
    (DPair.fst (DPair.snd (l3r7FixtureReach sideL))) indexL
    0 (the (RegistrationIndexState Nat) DGamma.CP3.emptyRegistrationIndex)
    (DPair.fst (DPair.snd (l3r7FixtureReach sideR))) indexR [] [] ->
  (stamp : RegistrationGeneration Nat) ->
  ( ( Elem stamp (indexedDeletedGenerations indexL) ->
        Elem stamp [MkRegistrationGeneration 3 8, MkRegistrationGeneration 1 2, MkRegistrationGeneration 2 4],
      Elem stamp [MkRegistrationGeneration 3 8, MkRegistrationGeneration 1 2, MkRegistrationGeneration 2 4] ->
        Elem stamp (indexedDeletedGenerations indexL)),
    ( Elem stamp (indexedDeletedGenerations indexR) ->
        Elem stamp [MkRegistrationGeneration 3 8, MkRegistrationGeneration 1 2, MkRegistrationGeneration 2 4],
      Elem stamp [MkRegistrationGeneration 3 8, MkRegistrationGeneration 1 2, MkRegistrationGeneration 2 4] ->
        Elem stamp (indexedDeletedGenerations indexR)))
l3r11CrossedExactDiscardRoster sideL sideR mapping {indexL} {indexR} accepted stamp =
  case l3r6AcceptedDiscardSides accepted of
    (scanL, scanR) => case l3r11CrossedScannerSiteCoverage sideL sideR mapping accepted of
      (coverL, coverR) =>
        ( (l3r11CrossedOnlyNativeDiscards sideL scanL stamp, \inRoster =>
            case l3r10OriginalWithdrawnBirth sideL stamp inRoster of
              (_ ** (_ ** (birth ** stamped))) =>
                replace {p = \generation => Elem generation (indexedDeletedGenerations indexL)} stamped (coverL birth)),
          (l3r11CrossedOnlyNativeDiscards sideR scanR stamp, \inRoster =>
            case l3r10OriginalWithdrawnBirth sideR stamp inRoster of
              (_ ** (_ ** (birth ** stamped))) =>
                replace {p = \generation => Elem generation (indexedDeletedGenerations indexR)} stamped (coverR birth)))
