module DGamma.L2R77RemoveRootSlots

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

%default total
%unbound_implicits off

||| Link the actual c+5 and c+4 occurrences to the two physical offsets
||| at the retained count-four cut, without deciding equality of names.
export
0 removeRootSlots : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  (middle : MixedPacketRead actual (FS (FS (FS FZ)))) ->
  (locatedActionOrdinal (oldPacketRoot actual) = S (transitionCount (removePairPrefix actual (mixedCut middle))),
   locatedActionOrdinal (mixedRootOccurrence middle) = transitionCount (removePairPrefix actual (mixedCut middle)))
removeRootSlots {actual} middle =
  (trans (fst (exchangeRootSlots actual))
    (trans (sym (plusSuccRightSucc (transitionCount (passagePrefix (reachedPassage actual))) 4))
      (cong S (sym (removePrefixCount actual (mixedCut middle))))),
   trans (mixedRootSlot middle) (sym (removePrefixCount actual (mixedCut middle))))
