module DGamma.CP5L3R12CrossedAcceptedCoverage

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R11CrossedScannerSiteCoverage
import DGamma.CP5L3R12CrossedSameInputs
import Data.List.Elem
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Every native generated occurrence on either original is in the discard
||| roster of the produced CP3 inputs. This is coverage of arbitrary actual
||| occurrences, not only a test of selected raw-name lookups.
public export
0 l3r12CrossedAcceptedCoverage : (sideL, sideR : Bool) ->
  ( ({child, parent : Nat} -> {component : Component Void (const Unit) Unit Void} ->
      (birth : LocatedGeneratedRegistration child parent component (DPair.fst (DPair.snd (l3r7FixtureReach sideL)))) ->
      Elem (registrationGeneration birth)
        (leftDeletedGenerations (generatedRegistrationTree (DPair.fst (l3r12CrossedSameInputs sideL sideR))))),
    ({child, parent : Nat} -> {component : Component Void (const Unit) Unit Void} ->
      (birth : LocatedGeneratedRegistration child parent component (DPair.fst (DPair.snd (l3r7FixtureReach sideR)))) ->
      Elem (registrationGeneration birth)
        (rightDeletedGenerations (generatedRegistrationTree (DPair.fst (l3r12CrossedSameInputs sideL sideR))))))
l3r12CrossedAcceptedCoverage sideL sideR =
  l3r11CrossedScannerSiteCoverage sideL sideR
    (generatedGenerationBijection (DPair.fst (l3r12CrossedSameInputs sideL sideR)))
    (generationTraceCorrespondence (generatedRegistrationTree (DPair.fst (l3r12CrossedSameInputs sideL sideR))))
