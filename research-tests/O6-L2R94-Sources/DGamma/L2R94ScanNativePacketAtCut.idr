module DGamma.L2R94ScanNativePacketAtCut

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R72PhysicalCut
import DGamma.L2R93PacketSlot
import DGamma.L2R93NextPacketSlot
import DGamma.L2R93PacketSpineFailure
import DGamma.L2R94SlotInput
import DGamma.L2R94SlotScanSpine
import DGamma.L2R94ReadSlotScanEnd
import DGamma.L2R94ReadSlotWithTail
import DGamma.L2R94ScanChildBirthFrame
import DGamma.L2R94ScanOwnerBeginFrame
import DGamma.L2R94ScanOwnerFinishFrame
import DGamma.L2R94ScanChildRetireFrame
import DGamma.L2R94ScanChildRemoveFrame

%default total
%unbound_implicits off

||| Inspect this proposed cut only. Each slot consumes precisely the tail
||| and forward read of its predecessor; no evaluator or cutoff is retried.
export
scanNativePacketAtCut : (ne : DecEq Nat) -> (ke : DecEq Bool) -> (moving : Component Bool (\_ => Unit) Unit String) ->
  {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 tape : Transitions a z} -> {0 ordinal : Nat} ->
  (cut : PhysicalCut tape ordinal) ->
  Either (PacketSpineFailure (Just ChildBirth) (cutSuffix cut))
    (SlotScanSpine ne ke moving (Just ChildBirth) (cutTrail cut) BirthInput)
scanNativePacketAtCut ne ke moving cut =
  readSlotWithTail ne ke moving ChildBirth (scanChildBirthFrame ne ke moving) (cutSuffix cut) (cutTrail cut) BirthInput
    (\bornTape, bornTrail, born =>
      readSlotWithTail ne ke moving OwnerBegin (scanOwnerBeginFrame ne ke moving) bornTape bornTrail born
        (\openedTape, openedTrail, opened =>
          readSlotWithTail ne ke moving OwnerFinish (scanOwnerFinishFrame ne ke moving) openedTape openedTrail opened
            (\finishedTape, finishedTrail, finished =>
              readSlotWithTail ne ke moving ChildRetire (scanChildRetireFrame ne ke moving) finishedTape finishedTrail finished
                (\retiredTape, retiredTrail, retired =>
                  readSlotWithTail ne ke moving ChildRemove (scanChildRemoveFrame ne ke moving) retiredTape retiredTrail retired
                    (readSlotScanEnd ne ke moving)))))
