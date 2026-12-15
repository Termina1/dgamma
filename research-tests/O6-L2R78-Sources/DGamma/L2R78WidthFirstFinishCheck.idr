module DGamma.L2R78WidthFirstFinishCheck

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.Coeffects
import DGamma.L2R2SmallStates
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
import DGamma.L2R78FinishPairPrefix

import DGamma.L2R75NativeRequests

import DGamma.L2R77UnconsNative
import DGamma.L2R78FinishNeighbors
import DGamma.L2R78RetainedFinish

%default total
%unbound_implicits off

||| Recover the shared-dictionary equation at the width-first head's
||| actual target by comparing the uncons views of the very same tape.
||| No equality between dictionary records is needed or asserted.
export
0 widthFirstFinishCheck :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  {three : MixedPacketRead actual (FS (FS FZ))} -> {two : MixedPacketRead actual (FS FZ)} ->
  (neighbors : FinishNeighbors three two) -> RetainedFinish (mixedCoreRest two) ->
  checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LAdvance 2) (mixedInserted two) =
    Just (LFinishTag, rightFinished neighbors)
widthFirstFinishCheck {two} neighbors retained = trans (retainedFinishCheck retained)
  (cong (\after => Just (LFinishTag, after))
    (mkDPairInjectiveFst (justInjective (cong unconsNative
      (trans (sym (retainedFinishHead retained)) (rightNativeCore neighbors))))))
