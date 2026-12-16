module DGamma.L2R75OldSegmentSplit

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R13PacketEndpointTransport
import DGamma.L2R72OriginalPacketTape
import DGamma.L2R72RestoredPassage

%default total
%unbound_implicits off

||| The actual original tape is prefix, native five-edge packet, checked
||| late Root, then the original remainder of the R72 restoration.
export
0 oldSegmentSplit :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  appendTransitions (passagePrefix (reachedPassage actual))
    (appendTransitions (assembledTrace (assembleCoreNative (oldFamily actual) (passageOldPacket (reachedPassage actual))))
      (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
        (OInsert (passageRoot (reachedPassage actual)) Root (passageComponent (reachedPassage actual)))
        OInsertTag (nativeLateRoot (restoredSquare actual))) (oldRemainder (restoredSquare actual)))) = run
oldSegmentSplit (MkRestoredPassage oldStates newStates passage originalExact _ _ square) =
  trans (cong (\tail => appendTransitions (passagePrefix passage)
    (appendTransitions (assembledTrace (assembleCoreNative oldStates (passageOldPacket passage))) tail))
    (nativeSuffixSplit square)) originalExact
