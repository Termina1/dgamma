module DGamma.L2R72OriginalPacketTape

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity

%default total
%unbound_implicits off

||| Runtime native tape; its transitions use the original checked equations.
public export
oldPacketTape :
  (oldStates, newStates : Nat -> SystemState Nat Bool (\_ => Unit) Unit String) ->
  {initial, oldFinal, newFinal : SystemState Nat Bool (\_ => Unit) Unit String} ->
  PacketPassage oldStates newStates initial oldFinal newFinal -> Transitions initial oldFinal
oldPacketTape oldStates newStates passage =
  appendTransitions (passagePrefix passage)
    (appendTransitions (assembledTrace (assembleCoreNative oldStates (passageOldPacket passage))) (passageOldSuffix passage))
