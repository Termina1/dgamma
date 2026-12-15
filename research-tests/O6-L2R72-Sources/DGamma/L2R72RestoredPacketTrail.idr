module DGamma.L2R72RestoredPacketTrail

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R8NativeWords
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPacketTape

%default total
%unbound_implicits off

||| The executable scanner receives the actual replayed states, including
||| the checked early Root, replayed packet and re-executed suffix.
public export
restoredPacketTrail :
  (oldStates, newStates : Nat -> SystemState Nat Bool (\_ => Unit) Unit String) ->
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (passage : PacketPassage oldStates newStates first oldEnd newEnd) ->
  DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\_ => Unit)
    (restoredPacketTape oldStates newStates passage)
restoredPacketTrail oldStates newStates passage =
  appendAvailability (appendAvailability (passagePrefixTrail passage)
    (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep (oldStates 0)
      (Fired {before = oldStates 0} {afterState = newStates 0} (fst fixtureDictionaries) (snd fixtureDictionaries)
        (OInsert (passageRoot passage) Root (passageComponent passage)) OInsertTag (passageEarlyRoot passage))
      NoTransitions (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd (newStates 0))))
    (appendAvailability (assembledTrail (assembleCoreNative newStates (passageNewPacket passage))) (passageNewSuffixTrail passage))
