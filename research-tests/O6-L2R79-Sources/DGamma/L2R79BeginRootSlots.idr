module DGamma.L2R79BeginRootSlots

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75CheckedReplay
import DGamma.L2R75NativeRequests
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R75OldPacketRoot
import DGamma.L2R75ExchangeRootSlots
import DGamma.L2R75MixedRootOccurrence
import DGamma.L2R75MixedRootSlot
import DGamma.L2R76RemovePairPrefix
import DGamma.L2R77RemovePrefixCount

import DGamma.L2R79BeginPairPrefix
import DGamma.L2R79BeginPrefixCount

%default total
%unbound_implicits off

||| Pin the actual located c+2 and c+1 births to the offsets beside the
||| count-one retained prefix. This uses the slot of each native tape.
export
0 beginRootSlots : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  (two : MixedPacketRead actual (FS FZ)) -> (one : MixedPacketRead actual FZ) ->
  (locatedActionOrdinal (mixedRootOccurrence two) = S (transitionCount (beginPairPrefix actual (mixedCut one))),
   locatedActionOrdinal (mixedRootOccurrence one) = transitionCount (beginPairPrefix actual (mixedCut one)))
beginRootSlots {actual} two one =
  (trans (mixedRootSlot two)
    (trans (sym (plusSuccRightSucc (transitionCount (passagePrefix (reachedPassage actual))) 1))
      (cong S (sym (beginPrefixCount actual (mixedCut one))))),
   trans (mixedRootSlot one) (sym (beginPrefixCount actual (mixedCut one))))
