module DGamma.L2R76MixedFourWidth

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R72RestoredPassage
import DGamma.L2R75CheckedReplay
import DGamma.L2R75NativeRequests
import DGamma.L2R75MixedPacketRead
import DGamma.L2R76FourCutRequests
import DGamma.L2R76NativeRequestCount
import DGamma.L2R76NativeWidthOne

%default total
%unbound_implicits off

||| First invert physical width on the successfully reached core. Rule
||| reading is a separate consumer on the edge that this exposes.
export
0 mixedFourWidth : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  (middle : MixedPacketRead actual (FS (FS (FS FZ)))) ->
  (edge : Transition (mixedInserted middle) (replayedEnd (mixedCoreRest middle)) **
    replayedTape (mixedCoreRest middle) = MoreTransitions edge NoTransitions)
mixedFourWidth {actual} middle = nativeWidthOne (replayedTape (mixedCoreRest middle))
  (trans (sym (nativeRequestCount (replayedTape (mixedCoreRest middle))))
    (cong length (trans (replayedRequests (mixedCoreRest middle)) (fourCutRequests actual (mixedCut middle)))))
