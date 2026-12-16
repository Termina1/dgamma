module DGamma.CP5L3R16CrossedControlRow

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R13ControlRoster
import DGamma.CP5L3R13CrossedRosterExact
import DGamma.CP5L3R13PacketRow
import DGamma.CP5L3R13ReadControlPacket
import Data.List.Elem
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Every actual generated-control packet lies in its three-row observation,
||| including packets returned by an arbitrary A9 inhabitant.
public export
0 l3r16CrossedControlRow : (side : Bool) ->
  (packet : LocatedGeneratedOrchestration Nat Void Unit Void (const Unit) (the (DecEq Nat) %search)
    (DPair.fst (DPair.snd (l3r7FixtureReach side)))) ->
  Elem (l3r13PacketRow packet)
    [(11, False, MkRegistrationGeneration 3 8),
     (12, False, if side then MkRegistrationGeneration 2 4 else MkRegistrationGeneration 1 2),
     (13, False, if side then MkRegistrationGeneration 1 2 else MkRegistrationGeneration 2 4)]
l3r16CrossedControlRow side packet =
  replace {p = Elem (l3r13PacketRow packet)} (l3r13CrossedRosterExact side)
    (l3r13ReadControlPacket (the (DecEq Nat) %search) (DPair.fst (DPair.snd (l3r7FixtureReach side))) packet)
