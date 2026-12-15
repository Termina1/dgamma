module DGamma.CP5L3R13CrossedReplaySuffix

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R11CrossedActualIdentityReplay
import DGamma.CP5L3R13OriginalReplaySuffix
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Given genuine capitals on the originals, the accepted scanner capital
||| and every replay argument can be produced; none is an additional oracle.
public export
0 l3r13CrossedReplaySuffix : (sideL, sideR : Bool) ->
  (protocol : RegistrationProtocol Void (const Unit) Unit Void) ->
  (inputs : SameOrchestrationModuloGenerated (the (DecEq Nat) %search) (the (DecEq Void) %search)
    (DPair.fst (DPair.snd (l3r7FixtureReach sideL))) (DPair.fst (DPair.snd (l3r7FixtureReach sideR)))) ->
  (leftCapital : IndependentCanonicalSchedule Nat Void Unit Void (const Unit) protocol
    (the (DecEq Nat) %search) (the (DecEq Void) %search) (DPair.fst (DPair.snd (l3r7FixtureReach sideL)))) ->
  (rightCapital : IndependentCanonicalSchedule Nat Void Unit Void (const Unit) protocol
    (the (DecEq Nat) %search) (the (DecEq Void) %search) (DPair.fst (DPair.snd (l3r7FixtureReach sideR)))) ->
  L3R13OriginalReplaySuffix Nat Void Unit Void (const Unit) protocol (the (DecEq Nat) %search) (the (DecEq Void) %search)
    (DPair.fst (DPair.snd (l3r7FixtureReach sideL))) (DPair.fst (DPair.snd (l3r7FixtureReach sideR))) inputs leftCapital rightCapital
l3r13CrossedReplaySuffix sideL sideR protocol inputs leftCapital rightCapital =
  case l3r11CrossedActualIdentityReplay sideL sideR protocol inputs leftCapital rightCapital of
    (replay, endpoint, bridge) =>
      L3R13ReplaySuffix
        (acceptedDeletionScannerCapitalSpike (the (DecEq Nat) %search) (the (DecEq Void) %search) protocol
          (DPair.fst (DPair.snd (l3r7FixtureReach sideL))) (DPair.fst (DPair.snd (l3r7FixtureReach sideR))) inputs leftCapital rightCapital)
        (canonicalFinal (canonicalSchedule leftCapital)) (canonicalTrace (canonicalSchedule leftCapital))
        replay endpoint (identityActionRegistrationReplayCorrespondence (canonicalTrace (canonicalSchedule leftCapital))) bridge
