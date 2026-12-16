module DGamma.L2R79BeginNewSplit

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
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R77MixedRootEdge
import DGamma.L2R79BeginPairPrefix
import DGamma.L2R79RetainedBeginFinish

import DGamma.L2R75NativeRequests

%default total
%unbound_implicits off

||| In the returned k=1 tape the actual Root is immediately followed by
||| the exact retained Begin, with the retained Finish still in its tail.
export
0 beginNewSplit :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (one : MixedPacketRead actual FZ) ->
  (recorded : RetainedBeginFinish (mixedCoreRest one)) ->
  appendTransitions (beginPairPrefix actual (mixedCut one))
    (MoreTransitions (mixedRootEdge one)
      (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 2) LBeginTag (retainedBeginCheck recorded))
        (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 2) LFinishTag (retainedNextCheck recorded))
          (appendTransitions (retainedControls recorded) (replayedTape (mixedSuffix one)))))) = mixedPacketTape one
beginNewSplit {actual} one recorded = cong
  (\core => appendTransitions (beginPairPrefix actual (mixedCut one))
    (MoreTransitions (mixedRootEdge one) (appendTransitions core (replayedTape (mixedSuffix one)))))
  (sym (retainedBeginHead recorded))
