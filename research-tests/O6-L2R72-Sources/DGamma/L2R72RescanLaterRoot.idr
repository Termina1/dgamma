module DGamma.L2R72RescanLaterRoot

import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RescanNativeRoot
import DGamma.L2R72RestoredMovedBirth
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPacketTrail
import DGamma.L2R72RestoredPassage
import DGamma.L2R72RootScanRead

%default total
%unbound_implicits off

||| A later ordinal is relative to the actual relocated Root, not the old
||| anchor. This query re-scans the restored tape; it does not transport any
||| old later phase or claim that a positive whole-tape check succeeded.
export
rescanLaterRoot : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) -> (slot : Nat) ->
  (0 later : LT (locatedActionOrdinal (restoredMovedBirth (oldFamily actual) (newFamily actual) (reachedPassage actual))) slot) ->
  Maybe (RootScanRead (fst fixtureDictionaries) (snd fixtureDictionaries)
    (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) slot)
rescanLaterRoot actual slot later = rescanNativeRoot (fst fixtureDictionaries) (snd fixtureDictionaries)
  (restoredPacketTape (oldFamily actual) (newFamily actual) (reachedPassage actual))
  (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) slot
