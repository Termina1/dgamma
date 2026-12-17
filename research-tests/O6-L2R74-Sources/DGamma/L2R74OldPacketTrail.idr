module DGamma.L2R74OldPacketTrail

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R8NativeWords
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72OriginalPacketTape

%default total
%unbound_implicits off

||| Source observations on the literal original tape retained by R72.
public export
oldPacketTrail :
  (oldStates, newStates : Nat -> SystemState Nat Bool (\_ => Unit) Unit String) ->
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (passage : PacketPassage oldStates newStates first oldEnd newEnd) ->
  DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\_ => Unit)
    (oldPacketTape oldStates newStates passage)
oldPacketTrail oldStates newStates passage = appendAvailability (passagePrefixTrail passage)
  (appendAvailability (assembledTrail (assembleCoreNative oldStates (passageOldPacket passage))) (passageOldSuffixTrail passage))
