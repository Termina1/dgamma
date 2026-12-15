module DGamma.L2R79BeginContinuationWords

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R6Iteration
import DGamma.Coeffects
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R26WordBirth
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R76NativeWordFromRequests
import DGamma.L2R77MixedSuffixRequestsSame
import DGamma.L2R77NativeChainHeadWord
import DGamma.L2R78RetainedFinish
import DGamma.L2R79RetainedBeginFinish
import DGamma.L2R79TwoBeginControls
import DGamma.L2R79OneBeginControls

%default total
%unbound_implicits off

||| Compare action words by reading the physical Finish, Retire and Remove
||| heads of each continuation, then observing the reached suffix words.
export
0 beginContinuationWords :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  (two : MixedPacketRead actual (FS FZ)) -> (one : MixedPacketRead actual FZ) ->
  (left : RetainedFinish (mixedCoreRest two)) -> (right : RetainedBeginFinish (mixedCoreRest one)) ->
  nativeActionWord (nativeTrailOfChain (appendTransitions (replayedTape (mixedCoreRest two)) (replayedTape (mixedSuffix two)))) =
  nativeActionWord (nativeTrailOfChain (MoreTransitions
    (Fired {before = retainedOpened right} {afterState = retainedFinished right}
      (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 2) LFinishTag (retainedNextCheck right))
    (appendTransitions (retainedControls right) (replayedTape (mixedSuffix one)))))
beginContinuationWords two one left right = case twoBeginControls two left of
  (_ ** (lr ** (ld ** (lx, lrOp, _, ldOp, _)))) => case oneBeginControls one right of
    (_ ** (rr ** (rd ** (rx, rrOp, _, rdOp, _)))) =>
      trans (cong (\core => nativeActionWord (nativeTrailOfChain (appendTransitions core (replayedTape (mixedSuffix two)))))
        (trans (retainedFinishHead left) (cong (MoreTransitions lf) lx)))
        (trans (steps lf lr ld (replayedTape (mixedSuffix two)) Refl lrOp ldOp)
          (trans (cong (\word => LAdvance 2 :: ORetire 5 :: ORemove 5 :: word) suffixWord)
            (trans (sym (steps rf rr rd (replayedTape (mixedSuffix one)) Refl rrOp rdOp))
              (cong (\core => nativeActionWord (nativeTrailOfChain (MoreTransitions rf (appendTransitions core (replayedTape (mixedSuffix one))))))
                (sym rx)))))
  where
    0 lf : Transition (mixedInserted two) (retainedAfter left)
    lf = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 2) LFinishTag (retainedFinishCheck left)

    0 rf : Transition (retainedOpened right) (retainedFinished right)
    rf = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 2) LFinishTag (retainedNextCheck right)

    0 suffixWord : nativeActionWord (nativeTrailOfChain (replayedTape (mixedSuffix two))) =
      nativeActionWord (nativeTrailOfChain (replayedTape (mixedSuffix one)))
    suffixWord = trans (nativeWordFromRequests (nativeTrailOfChain (replayedTape (mixedSuffix two))))
      (trans (cong (map fst) (mixedSuffixRequestsSame two one))
        (sym (nativeWordFromRequests (nativeTrailOfChain (replayedTape (mixedSuffix one))))))

    0 steps : {a, b, c, d, e : SystemState Nat Bool (\_ => Unit) Unit String} ->
      (f : Transition a b) -> (r : Transition b c) -> (m : Transition c d) -> (tail : Transitions d e) ->
      (0 finishLabel : transitionAction f = LAdvance 2) ->
      (0 retireLabel : transitionAction r = ORetire 5) -> (0 removeLabel : transitionAction m = ORemove 5) ->
      nativeActionWord (nativeTrailOfChain (MoreTransitions f (MoreTransitions r (MoreTransitions m tail)))) =
      LAdvance 2 :: ORetire 5 :: ORemove 5 :: nativeActionWord (nativeTrailOfChain tail)
    steps f r m tail finishLabel retireLabel removeLabel =
      trans (nativeChainHeadWord f (MoreTransitions r (MoreTransitions m tail)))
        (cong2 (::) finishLabel (trans (nativeChainHeadWord r (MoreTransitions m tail))
          (cong2 (::) retireLabel (trans (nativeChainHeadWord m tail)
            (cong (\action => action :: nativeActionWord (nativeTrailOfChain tail)) removeLabel)))))
