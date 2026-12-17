module DGamma.L2R78OldFinishCheck

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import Data.Fin
import Data.Nat
import DGamma.CP3
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R77ThreeCutResidual
import DGamma.L2R78TwoCutResidual

%default total
%unbound_implicits off

||| The original packet equation, transported along the exact residual
||| identities of the two literal cuts. No Finish is re-evaluated.
export
0 oldFinishCheck :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  (two : MixedPacketCut actual (FS FZ)) -> (three : MixedPacketCut actual (FS (FS FZ))) ->
  checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LAdvance 2) (segmentState two) =
    Just (LFinishTag, segmentState three)
oldFinishCheck actual two three = trans
  (cong (checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LAdvance 2))
    (mkDPairInjectiveFst (twoCutResidual actual two)))
  (trans (finishEdge (passageOldPacket (reachedPassage actual)))
    (cong (\after => Just (LFinishTag, after)) (sym (mkDPairInjectiveFst (threeCutResidual actual three)))))
