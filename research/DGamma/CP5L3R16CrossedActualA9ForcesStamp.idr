module DGamma.CP5L3R16CrossedActualA9ForcesStamp

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R16CrossedA9ForcesStamp
import DGamma.CP5L3R16CrossedControlPacket
import DGamma.CP5L3R16CrossedControlRow
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Necessity for any A9 witness on the two authentic crossed R7 tapes, not
||| a property restricted to the canonical R13 pairing producer.
public export
0 l3r16CrossedActualA9ForcesStamp : (mapping : RegistrationGenerationBijection Nat) ->
  GeneratedOrchestrationMatched Nat Void Unit Void (const Unit) (the (DecEq Nat) %search)
    (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd (l3r7FixtureReach True))) mapping ->
  generationForward mapping (MkRegistrationGeneration 1 2) = MkRegistrationGeneration 2 4
l3r16CrossedActualA9ForcesStamp mapping paired =
  l3r16CrossedA9ForcesStamp (the (DecEq Nat) %search)
    (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd (l3r7FixtureReach True)))
    mapping paired (l3r16CrossedControlPacket False) (l3r16CrossedControlRow True)
