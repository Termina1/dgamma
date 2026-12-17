module DGamma.L2R72RestoredPacketTape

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
restoredPacketTape :
  (oldStates, newStates : Nat -> SystemState Nat Bool (\_ => Unit) Unit String) ->
  {initial, oldFinal, newFinal : SystemState Nat Bool (\_ => Unit) Unit String} ->
  PacketPassage oldStates newStates initial oldFinal newFinal -> Transitions initial newFinal
restoredPacketTape oldStates newStates passage =
  appendTransitions (appendTransitions (passagePrefix passage)
    (MoreTransitions (Fired {before = oldStates 0} {afterState = newStates 0}
      (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert (passageRoot passage) Root (passageComponent passage))
      OInsertTag (passageEarlyRoot passage)) NoTransitions))
    (appendTransitions (assembledTrace (assembleCoreNative newStates (passageNewPacket passage))) (passageNewSuffix passage))
