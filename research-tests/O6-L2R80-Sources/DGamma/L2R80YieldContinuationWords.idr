module DGamma.L2R80YieldContinuationWords

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R2SmallStates
import DGamma.L2R6Iteration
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
import DGamma.L2R76NativePacketRemove
import DGamma.L2R76NativeWordFromRequests
import DGamma.L2R77NativeChainHeadWord
import DGamma.L2R77NativePacketRetire
import DGamma.L2R78NativePacketFinish
import DGamma.L2R79NativePacketBegin
import DGamma.L2R79RetainedBeginFinish
import DGamma.L2R79OneBeginControls
import DGamma.L2R80RestoredYieldTail

%default total
%unbound_implicits off

||| Read the four physical continuation labels in each tape. Only the
||| independently replayed shared suffix is compared by projecting requests
||| to words, not by identifying the whole continuation request tapes.
export
0 yieldContinuationWords :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (one : MixedPacketRead actual FZ) ->
  (recorded : RetainedBeginFinish (mixedCoreRest one)) ->
  nativeActionWord (nativeTrailOfChain (appendTransitions (replayedTape (mixedCoreRest one)) (replayedTape (mixedSuffix one)))) =
  nativeActionWord (nativeTrailOfChain (restoredYieldTail actual))
yieldContinuationWords {actual} one recorded = case oneBeginControls one recorded of
  (_ ** (r ** (m ** (exact, rOp, _, mOp, _)))) => trans
    (cong (\core => nativeActionWord (nativeTrailOfChain (appendTransitions core (replayedTape (mixedSuffix one)))))
      (trans (retainedBeginHead recorded) (cong (\tail => MoreTransitions lb (MoreTransitions lf tail)) exact)))
    (trans (steps lb lf r m (replayedTape (mixedSuffix one)) Refl Refl rOp mOp)
      (trans (cong (\word => LBegin 2 :: LAdvance 2 :: ORetire 5 :: ORemove 5 :: word) suffixWord)
        (sym (steps (packetBegin (newFamily actual) (passageNewPacket (reachedPassage actual)))
          (packetFinish (newFamily actual) (passageNewPacket (reachedPassage actual)))
          (packetRetire (newFamily actual) (passageNewPacket (reachedPassage actual)))
          (packetRemove (newFamily actual) (passageNewPacket (reachedPassage actual)))
          (passageNewSuffix (reachedPassage actual)) Refl Refl Refl Refl))))
  where
    0 lb : Transition (mixedInserted one) (retainedOpened recorded)
    lb = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 2) LBeginTag (retainedBeginCheck recorded)

    0 lf : Transition (retainedOpened recorded) (retainedFinished recorded)
    lf = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 2) LFinishTag (retainedNextCheck recorded)

    0 suffixWord : nativeActionWord (nativeTrailOfChain (replayedTape (mixedSuffix one))) =
      nativeActionWord (nativeTrailOfChain (passageNewSuffix (reachedPassage actual)))
    suffixWord = trans (nativeWordFromRequests (nativeTrailOfChain (replayedTape (mixedSuffix one))))
      (trans (cong (map fst) (replayedRequests (mixedSuffix one)))
        (sym (nativeWordFromRequests (nativeTrailOfChain (passageNewSuffix (reachedPassage actual))))))

    0 steps : {a, b, c, d, e, f : SystemState Nat Bool (\_ => Unit) Unit String} ->
      (opening : Transition a b) -> (finishing : Transition b c) -> (retiring : Transition c d) -> (removing : Transition d e) ->
      (tail : Transitions e f) ->
      (0 beginLabel : transitionAction opening = LBegin 2) -> (0 finishLabel : transitionAction finishing = LAdvance 2) ->
      (0 retireLabel : transitionAction retiring = ORetire 5) -> (0 removeLabel : transitionAction removing = ORemove 5) ->
      nativeActionWord (nativeTrailOfChain (MoreTransitions opening (MoreTransitions finishing (MoreTransitions retiring (MoreTransitions removing tail))))) =
      LBegin 2 :: LAdvance 2 :: ORetire 5 :: ORemove 5 :: nativeActionWord (nativeTrailOfChain tail)
    steps opening finishing retiring removing tail beginLabel finishLabel retireLabel removeLabel =
      trans (nativeChainHeadWord opening (MoreTransitions finishing (MoreTransitions retiring (MoreTransitions removing tail))))
        (cong2 (::) beginLabel (trans (nativeChainHeadWord finishing (MoreTransitions retiring (MoreTransitions removing tail)))
          (cong2 (::) finishLabel (trans (nativeChainHeadWord retiring (MoreTransitions removing tail))
            (cong2 (::) retireLabel (trans (nativeChainHeadWord removing tail)
              (cong (\action => action :: nativeActionWord (nativeTrailOfChain tail)) removeLabel)))))))
