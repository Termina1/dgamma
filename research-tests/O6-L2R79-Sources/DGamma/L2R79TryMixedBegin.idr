module DGamma.L2R79TryMixedBegin

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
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

import DGamma.L2R72CheckedAt
import DGamma.L2R72EvaluateExpected
import DGamma.L2R72AttemptRootInsert
import DGamma.L2R72RootInsertTrial
import DGamma.L2R72EliminateRootTrial
import DGamma.L2R75ReadMixedPacketCut
import DGamma.L2R75ReplayRequests
import DGamma.L2R75MixedPacketRefusal
import DGamma.L2R75ReplayRejection
import DGamma.L2R79RetainedBeginFinish
import DGamma.L2R79PrependRetainedBegin
import DGamma.L2R79OneCutRequests

%default total
%unbound_implicits off

||| Try the actual count-one cut. Retain the successful Begin and next
||| Finish, and use the R75 evaluator for all remaining requests.
||| No equality to a separately evaluated mixed order is assumed.
export
tryMixedBegin :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  Either (MixedPacketRefusal actual FZ)
    (one : MixedPacketRead actual FZ ** RetainedBeginFinish (mixedCoreRest one))
tryMixedBegin actual = atCut (readMixedPacketCut actual FZ)
  where
    atCut : (cut : MixedPacketCut actual FZ) -> Either (MixedPacketRefusal actual FZ)
      (one : MixedPacketRead actual FZ ** RetainedBeginFinish (mixedCoreRest one))
    atCut cut = eliminateRootTrial {ne = fst fixtureDictionaries} {ke = snd fixtureDictionaries}
      {root = passageRoot (reachedPassage actual)} {comp = passageComponent (reachedPassage actual)} {before = segmentState cut}
      (\_ => Either (MixedPacketRefusal actual FZ)
        (one : MixedPacketRead actual FZ ** RetainedBeginFinish (mixedCoreRest one)))
      (\row, found => Left (MixedNamePresent {actual} {slot = FZ} cut row found))
      (\absent, refused => Left (MixedInsertRefused {actual} {slot = FZ} cut absent refused))
      continue
      (attemptRootInsert (fst fixtureDictionaries) (snd fixtureDictionaries)
        (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual)) (segmentState cut))
      where
        0 exactHead : nativeRequests (segmentRight cut) = (LBegin 2, LBeginTag) :: (LAdvance 2, LFinishTag) :: drop 2 (nativeRequests (segmentRight cut))
        exactHead = trans (oneCutRequests actual cut)
          (cong (\more => (LBegin 2, LBeginTag) :: (LAdvance 2, LFinishTag) :: more)
            (sym (cong (drop 2) (oneCutRequests actual cut))))

        continue : (next : SystemState Nat Bool (\_ => Unit) Unit String) ->
          (0 absent : lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
            {value = \_ => Unit} (passageRoot (reachedPassage actual)) (registry (segmentState cut)) = Nothing) ->
          (0 inserted : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
            (OInsert (passageRoot (reachedPassage actual)) Root (passageComponent (reachedPassage actual)))
            (segmentState cut) = Just (OInsertTag, next)) ->
          Either (MixedPacketRefusal actual FZ) (one : MixedPacketRead actual FZ ** RetainedBeginFinish (mixedCoreRest one))
        continue next absent inserted = case evaluateExpected (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 2) next LBeginTag of
          Left (Left refused) => rejectCore (RejectedAction refused)
          Left (Right (seen ** mismatch)) => rejectCore (RejectedTag seen mismatch)
          Right (opened ** begin) => case evaluateExpected (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 2) opened LFinishTag of
            Left (Left refused) => rejectCore (RejectedAfter opened begin (RejectedAction refused))
            Left (Right (seen ** mismatch)) => rejectCore (RejectedAfter opened begin (RejectedTag seen mismatch))
            Right (finished ** finish) => case replayRequests (fst fixtureDictionaries) (snd fixtureDictionaries)
              finished (drop 2 (nativeRequests (segmentRight cut))) of
              Left refusal => rejectCore (RejectedAfter opened begin (RejectedAfter finished finish refusal))
              Right rest => case prependRetainedBegin next opened finished begin finish (nativeRequests (segmentRight cut))
                (drop 2 (nativeRequests (segmentRight cut))) exactHead rest of
                (core ** retained) => case replayRequests (fst fixtureDictionaries) (snd fixtureDictionaries)
                  (replayedEnd core) (nativeRequests (passageNewSuffix (reachedPassage actual))) of
                    Left refusal => Left (MixedSuffixRefused {actual} {slot = FZ} cut next inserted core refusal)
                    Right suffix => Right (MkMixedPacketRead {actual} {slot = FZ} cut next absent inserted core suffix ** retained)
          where
            rejectCore : ReplayRejection (fst fixtureDictionaries) (snd fixtureDictionaries) next
              ((LBegin 2, LBeginTag) :: (LAdvance 2, LFinishTag) :: drop 2 (nativeRequests (segmentRight cut))) ->
              Either (MixedPacketRefusal actual FZ) (one : MixedPacketRead actual FZ ** RetainedBeginFinish (mixedCoreRest one))
            rejectCore refusal = Left (MixedCoreRefused {actual} {slot = FZ} cut next inserted
              (replace {p = ReplayRejection (fst fixtureDictionaries) (snd fixtureDictionaries) next} (sym exactHead) refusal))
