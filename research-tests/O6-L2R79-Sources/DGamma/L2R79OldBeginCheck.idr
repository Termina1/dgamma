module DGamma.L2R79OldBeginCheck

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
import DGamma.L2R79OneCutResidual
import DGamma.L2R78TwoCutResidual

%default total
%unbound_implicits off

||| The original packet equation, transported along the exact residual
||| identities of the two literal cuts. No Begin is re-evaluated.
export
0 oldBeginCheck :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  (one : MixedPacketCut actual FZ) -> (two : MixedPacketCut actual (FS FZ)) ->
  checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LBegin 2) (segmentState one) =
    Just (LBeginTag, segmentState two)
oldBeginCheck actual one two = trans
  (cong (checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LBegin 2))
    (mkDPairInjectiveFst (oneCutResidual actual one)))
  (trans (beginEdge (passageOldPacket (reachedPassage actual)))
    (cong (\after => Just (LBeginTag, after)) (sym (mkDPairInjectiveFst (twoCutResidual actual two)))))
