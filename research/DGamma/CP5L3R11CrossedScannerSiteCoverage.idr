module DGamma.CP5L3R11CrossedScannerSiteCoverage

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R11CrossedEveryClosedBirth
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Site-wise coverage, not just a list of selected witnesses: every indexed
||| native generated occurrence is discarded by the supplied correspondence.
||| The side selectors range only over the two existing original tapes.
public export
0 l3r11CrossedScannerSiteCoverage : (sideL, sideR : Bool) ->
  (mapping : RegistrationGenerationBijection Nat) ->
  {indexL, indexR : RegistrationIndexState Nat} ->
  RegistrationTraceCorrespondence (the (DecEq Nat) %search) mapping
    0 (the (RegistrationIndexState Nat) DGamma.CP3.emptyRegistrationIndex)
    (DPair.fst (DPair.snd (l3r7FixtureReach sideL))) indexL
    0 (the (RegistrationIndexState Nat) DGamma.CP3.emptyRegistrationIndex)
    (DPair.fst (DPair.snd (l3r7FixtureReach sideR))) indexR [] [] ->
  ( ({child, parent : Nat} -> {component : Component Void (const Unit) Unit Void} ->
       (birth : LocatedGeneratedRegistration child parent component
         (DPair.fst (DPair.snd (l3r7FixtureReach sideL)))) ->
       Elem (registrationGeneration birth) (indexedDeletedGenerations indexL)),
    ({child, parent : Nat} -> {component : Component Void (const Unit) Unit Void} ->
       (birth : LocatedGeneratedRegistration child parent component
         (DPair.fst (DPair.snd (l3r7FixtureReach sideR)))) ->
       Elem (registrationGeneration birth) (indexedDeletedGenerations indexR)))
l3r11CrossedScannerSiteCoverage sideL sideR mapping {indexL} {indexR} accepted =
  (\birth => deletedClassificationForcesLeftScannerDiscardSpike (the (DecEq Nat) %search)
      mapping indexL indexR accepted (registrationGeneration birth) (l3r11CrossedEveryClosedBirth sideL birth),
   \birth => deletedClassificationForcesRightScannerDiscardSpike (the (DecEq Nat) %search)
      mapping indexL indexR accepted (registrationGeneration birth) (l3r11CrossedEveryClosedBirth sideR birth))
