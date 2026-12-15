module DGamma.L2R75NewSegmentSplit

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPassage

%default total
%unbound_implicits off

||| Same physical prefix as the original. The actual checked Root now
||| precedes the replayed five-edge packet and the actual restored suffix.
export
0 newSegmentSplit :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  appendTransitions (passagePrefix (reachedPassage actual))
    (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
      (OInsert (passageRoot (reachedPassage actual)) Root (passageComponent (reachedPassage actual)))
      OInsertTag (passageEarlyRoot (reachedPassage actual)))
      (appendTransitions (assembledTrace (assembleCoreNative (newFamily actual) (passageNewPacket (reachedPassage actual))))
        (passageNewSuffix (reachedPassage actual)))) =
  restoredPacketTape (oldFamily actual) (newFamily actual) (reachedPassage actual)
newSegmentSplit (MkRestoredPassage oldStates newStates passage _ _ _ _) =
  sym (appendTransitionsAssociative (passagePrefix passage)
    (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
      (OInsert (passageRoot passage) Root (passageComponent passage)) OInsertTag (passageEarlyRoot passage)) NoTransitions)
    (appendTransitions (assembledTrace (assembleCoreNative newStates (passageNewPacket passage))) (passageNewSuffix passage)))
