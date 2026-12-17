module DGamma.L2R75MixedRootSlot

import Data.Fin
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R18ReleaseInterval
import DGamma.L2R75MixedRootOccurrence

%default total
%unbound_implicits off

||| In a successful interior tape the moved Root is literally at c+k,
||| k in 1..4. Neither the order of the catalog nor a readback rank is used.
export
0 mixedRootSlot :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> {slot : Fin 4} ->
  (middle : MixedPacketRead actual slot) ->
  locatedActionOrdinal (mixedRootOccurrence middle) = transitionCount (passagePrefix (reachedPassage actual)) + S (finToNat slot)
mixedRootSlot {actual} middle = trans (releaseAppendCount (passagePrefix (reachedPassage actual)) (segmentLeft (mixedCut middle)))
  (cong (transitionCount (passagePrefix (reachedPassage actual)) +) (segmentOffset (mixedCut middle)))
