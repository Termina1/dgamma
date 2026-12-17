module DGamma.L2R75ExactPacketExchange

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R13PacketEndpointTransport
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPassage
import DGamma.L2R75OldSegmentSplit
import DGamma.L2R75NewSegmentSplit
import DGamma.L2R75NativePacketExchange

%default total
%unbound_implicits off

||| Recover the shared typed prefix, both core executions, the two
||| placements of the actual requested Root, and the two literal splits
||| from the one R72 restoration. No proof of a mixed order is used.
export
0 exactPacketExchange :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  NativePacketExchange run (restoredPacketTape (oldFamily actual) (newFamily actual) (reachedPassage actual)) root comp
exactPacketExchange actual@(MkRestoredPassage oldStates newStates passage _ Refl Refl square) =
  MkNativePacketExchange oldStates newStates (passagePrefix passage) (passagePrefixTrail passage)
    (passageOldPacket passage) (passageNewPacket passage) (lateRootState square) (nativeLateRoot square) (passageEarlyRoot passage)
    (oldRemainder square) (passageNewSuffix passage) (oldRemainderTrail square) (passageNewSuffixTrail passage)
    (oldSegmentSplit actual) (newSegmentSplit actual)
