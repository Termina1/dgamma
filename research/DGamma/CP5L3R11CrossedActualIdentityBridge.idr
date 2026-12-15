module DGamma.CP5L3R11CrossedActualIdentityBridge

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R9CrossedNoSupportedBirth
import DGamma.CP5L3R11CrossedAcceptedRootFixed
import DGamma.CP5L3R11CrossedCanonicalNominal
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Supply the exact indexed bridge for identity replay of the actual left
||| accepted canonical trace. Both capitals and the accepted O21 same-inputs
||| field are still supplied. No projected tape or extra equality is used.
public export
0 l3r11CrossedActualIdentityBridge : (sideL, sideR : Bool) ->
  (protocol : RegistrationProtocol Void (const Unit) Unit Void) ->
  (inputs : SameOrchestrationModuloGenerated (the (DecEq Nat) %search) (the (DecEq Void) %search)
    (DPair.fst (DPair.snd (l3r7FixtureReach sideL))) (DPair.fst (DPair.snd (l3r7FixtureReach sideR)))) ->
  (leftCapital : IndependentCanonicalSchedule Nat Void Unit Void (const Unit) protocol
    (the (DecEq Nat) %search) (the (DecEq Void) %search) (DPair.fst (DPair.snd (l3r7FixtureReach sideL)))) ->
  (rightCapital : IndependentCanonicalSchedule Nat Void Unit Void (const Unit) protocol
    (the (DecEq Nat) %search) (the (DecEq Void) %search) (DPair.fst (DPair.snd (l3r7FixtureReach sideR)))) ->
  ReplayedCanonicalEndpointBridge Nat Void Unit Void (const Unit) protocol
    (the (DecEq Nat) %search) (the (DecEq Void) %search)
    (DPair.fst (DPair.snd (l3r7FixtureReach sideL))) (DPair.fst (DPair.snd (l3r7FixtureReach sideR)))
    inputs leftCapital (canonicalTrace (canonicalSchedule leftCapital))
    (identityActionRegistrationReplayCorrespondence (canonicalTrace (canonicalSchedule leftCapital))) rightCapital
l3r11CrossedActualIdentityBridge sideL sideR protocol inputs leftCapital rightCapital =
  case l3r11CrossedCanonicalNominal sideL sideR protocol leftCapital rightCapital
    (expectedBridgeBijection inputs) (l3r11CrossedAcceptedRootFixed sideL sideR inputs) of
    MkSystemEquivalentByRenaming ambient tables controls =>
      MkReplayedCanonicalEndpointBridge ambient tables controls
        (\occurrence, supported => void (l3r9CrossedNoSupportedBirth sideL
          (generationName (registrationGeneration occurrence)) supported))
