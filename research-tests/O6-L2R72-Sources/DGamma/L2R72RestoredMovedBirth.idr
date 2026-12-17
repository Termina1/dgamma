module DGamma.L2R72RestoredMovedBirth

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPacketTape

%default total
%unbound_implicits off

||| Read the checked earlier Root back on the actual restored tape.
||| Its ordinal is the length of the unmodified physical prefix.
export
restoredMovedBirth :
  (oldStates, newStates : Nat -> SystemState Nat Bool (\_ => Unit) Unit String) ->
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (passage : PacketPassage oldStates newStates first oldEnd newEnd) ->
  LocatedActionOccurrence (OInsert (passageRoot passage) Root (passageComponent passage))
    (restoredPacketTape oldStates newStates passage)
restoredMovedBirth oldStates newStates {newEnd} passage = MkLocatedActionOccurrence
  (oldStates 0) (newStates 0) (passagePrefix passage) birth continuation Refl
  (sym (appendTransitionsAssociative (passagePrefix passage) (MoreTransitions birth NoTransitions) continuation))
  where
    birth : Transition (oldStates 0) (newStates 0)
    birth = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert (passageRoot passage) Root (passageComponent passage))
      OInsertTag (passageEarlyRoot passage)

    continuation : Transitions (newStates 0) newEnd
    continuation = appendTransitions (assembledTrace (assembleCoreNative newStates (passageNewPacket passage))) (passageNewSuffix passage)
