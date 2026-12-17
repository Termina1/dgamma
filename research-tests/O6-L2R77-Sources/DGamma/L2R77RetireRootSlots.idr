module DGamma.L2R77RetireRootSlots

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

import DGamma.L2R77RetirePairPrefix
import DGamma.L2R77RetirePrefixCount

%default total
%unbound_implicits off

||| Pin the actual located c+4 and c+3 births to the offsets beside the
||| count-three retained prefix. This uses the slot of each native tape.
export
0 retireRootSlots : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  (four : MixedPacketRead actual (FS (FS (FS FZ)))) -> (three : MixedPacketRead actual (FS (FS FZ))) ->
  (locatedActionOrdinal (mixedRootOccurrence four) = S (transitionCount (retirePairPrefix actual (mixedCut three))),
   locatedActionOrdinal (mixedRootOccurrence three) = transitionCount (retirePairPrefix actual (mixedCut three)))
retireRootSlots {actual} four three =
  (trans (mixedRootSlot four)
    (trans (sym (plusSuccRightSucc (transitionCount (passagePrefix (reachedPassage actual))) 3))
      (cong S (sym (retirePrefixCount actual (mixedCut three))))),
   trans (mixedRootSlot three) (sym (retirePrefixCount actual (mixedCut three))))
