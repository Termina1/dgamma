module DGamma.L2R78FinishRootSlots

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

import DGamma.L2R78FinishPairPrefix
import DGamma.L2R78FinishPrefixCount

%default total
%unbound_implicits off

||| Pin the actual located c+3 and c+2 births to the offsets beside the
||| count-two retained prefix. This uses the slot of each native tape.
export
0 finishRootSlots : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  (three : MixedPacketRead actual (FS (FS FZ))) -> (two : MixedPacketRead actual (FS FZ)) ->
  (locatedActionOrdinal (mixedRootOccurrence three) = S (transitionCount (finishPairPrefix actual (mixedCut two))),
   locatedActionOrdinal (mixedRootOccurrence two) = transitionCount (finishPairPrefix actual (mixedCut two)))
finishRootSlots {actual} three two =
  (trans (mixedRootSlot three)
    (trans (sym (plusSuccRightSucc (transitionCount (passagePrefix (reachedPassage actual))) 2))
      (cong S (sym (finishPrefixCount actual (mixedCut two))))),
   trans (mixedRootSlot two) (sym (finishPrefixCount actual (mixedCut two))))
