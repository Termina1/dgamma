module DGamma.CP5L3R16CrossedControlPacket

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
import DGamma.CP5L3R13ReifyControlPacket
import Data.List.Elem
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Reify any of the three genuine generated controls, preserving all row
||| coordinates, on the selected actual original tape.
public export
0 l3r16CrossedControlPacket : (side : Bool) ->
  {row : (Nat, Bool, RegistrationGeneration Nat)} ->
  Elem row [(11, False, MkRegistrationGeneration 3 8),
     (12, False, if side then MkRegistrationGeneration 2 4 else MkRegistrationGeneration 1 2),
     (13, False, if side then MkRegistrationGeneration 1 2 else MkRegistrationGeneration 2 4)] ->
  (packet : LocatedGeneratedOrchestration Nat Void Unit Void (const Unit) (the (DecEq Nat) %search)
    (DPair.fst (DPair.snd (l3r7FixtureReach side))) ** l3r13PacketRow packet = row)
l3r16CrossedControlPacket side {row} member =
  l3r13ReifyControlPacket (the (DecEq Nat) %search) (DPair.fst (DPair.snd (l3r7FixtureReach side)))
    (replace {p = Elem row} (sym (l3r13CrossedRosterExact side)) member)
