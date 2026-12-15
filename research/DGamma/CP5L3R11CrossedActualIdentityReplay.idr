module DGamma.CP5L3R11CrossedActualIdentityReplay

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
import DGamma.CP5L3R11CrossedActualIdentityBridge
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Supply the whole replay suffix of the original O21 arguments at identity
||| replay of the actual left canonical tape. The occurrence argument is
||| literally `identityActionRegistrationReplayCorrespondence` on that tape.
||| No extra replay data, canonical identification, or map equality is supplied.
public export
0 l3r11CrossedActualIdentityReplay : (sideL, sideR : Bool) ->
  (protocol : RegistrationProtocol Void (const Unit) Unit Void) ->
  (inputs : SameOrchestrationModuloGenerated (the (DecEq Nat) %search) (the (DecEq Void) %search)
    (DPair.fst (DPair.snd (l3r7FixtureReach sideL))) (DPair.fst (DPair.snd (l3r7FixtureReach sideR)))) ->
  (leftCapital : IndependentCanonicalSchedule Nat Void Unit Void (const Unit) protocol
    (the (DecEq Nat) %search) (the (DecEq Void) %search) (DPair.fst (DPair.snd (l3r7FixtureReach sideL)))) ->
  (rightCapital : IndependentCanonicalSchedule Nat Void Unit Void (const Unit) protocol
    (the (DecEq Nat) %search) (the (DecEq Void) %search) (DPair.fst (DPair.snd (l3r7FixtureReach sideR)))) ->
  ( RelationalReplayCorrespondence Nat Void Unit Void (const Unit)
      (canonicalTrace (canonicalSchedule leftCapital)) (canonicalTrace (canonicalSchedule leftCapital)),
    RelationalReplayEndpoint Nat Void Unit Void (const Unit) (the (DecEq Nat) %search) (the (DecEq Void) %search)
      (canonicalFinal (canonicalSchedule leftCapital)) (canonicalFinal (canonicalSchedule leftCapital)),
    ReplayedCanonicalEndpointBridge Nat Void Unit Void (const Unit) protocol
      (the (DecEq Nat) %search) (the (DecEq Void) %search)
      (DPair.fst (DPair.snd (l3r7FixtureReach sideL))) (DPair.fst (DPair.snd (l3r7FixtureReach sideR)))
      inputs leftCapital (canonicalTrace (canonicalSchedule leftCapital))
      (identityActionRegistrationReplayCorrespondence (canonicalTrace (canonicalSchedule leftCapital))) rightCapital)
l3r11CrossedActualIdentityReplay sideL sideR protocol inputs leftCapital rightCapital =
  ( identityRelationalReplayCorrespondence (canonicalTrace (canonicalSchedule leftCapital)),
    relationalReplayEndpointReflexiveSpike (the (DecEq Nat) %search) (the (DecEq Void) %search)
      (canonicalFinal (canonicalSchedule leftCapital)) (replayFinalWellFormed (canonicalReplayPremises leftCapital)),
    l3r11CrossedActualIdentityBridge sideL sideR protocol inputs leftCapital rightCapital)
