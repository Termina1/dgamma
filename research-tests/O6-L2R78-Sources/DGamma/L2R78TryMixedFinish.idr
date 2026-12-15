module DGamma.L2R78TryMixedFinish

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
import DGamma.L2R78RetainedFinish
import DGamma.L2R78PrependRetainedFinish
import DGamma.L2R78TwoCutRequests

%default total
%unbound_implicits off

||| Enter the genuine count-two cut and preserve the actually fired
||| Finish equation. The rest of the core and the whole reached suffix use
||| the existing R75 request interpreter. No duplicate Finish trial.
export
tryMixedFinish :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  Either (MixedPacketRefusal actual (FS FZ))
    (two : MixedPacketRead actual (FS FZ) ** RetainedFinish (mixedCoreRest two))
tryMixedFinish actual = atCut (readMixedPacketCut actual (FS FZ))
  where
    atCut : (cut : MixedPacketCut actual (FS FZ)) -> Either (MixedPacketRefusal actual (FS FZ))
      (two : MixedPacketRead actual (FS FZ) ** RetainedFinish (mixedCoreRest two))
    atCut cut = eliminateRootTrial {ne = fst fixtureDictionaries} {ke = snd fixtureDictionaries}
      {root = passageRoot (reachedPassage actual)} {comp = passageComponent (reachedPassage actual)} {before = segmentState cut}
      (\_ => Either (MixedPacketRefusal actual (FS FZ))
        (two : MixedPacketRead actual (FS FZ) ** RetainedFinish (mixedCoreRest two)))
      (\row, found => Left (MixedNamePresent {actual} {slot = FS FZ} cut row found))
      (\absent, refused => Left (MixedInsertRefused {actual} {slot = FS FZ} cut absent refused))
      continue
      (attemptRootInsert (fst fixtureDictionaries) (snd fixtureDictionaries)
        (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual)) (segmentState cut))
      where
        0 exactHead : nativeRequests (segmentRight cut) = (LAdvance 2, LFinishTag) :: drop 1 (nativeRequests (segmentRight cut))
        exactHead = trans (twoCutRequests actual cut)
          (cong ((LAdvance 2, LFinishTag) ::) (sym (cong (drop 1) (twoCutRequests actual cut))))

        continue : (next : SystemState Nat Bool (\_ => Unit) Unit String) ->
          (0 absent : lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
            {value = \_ => Unit} (passageRoot (reachedPassage actual)) (registry (segmentState cut)) = Nothing) ->
          (0 inserted : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
            (OInsert (passageRoot (reachedPassage actual)) Root (passageComponent (reachedPassage actual)))
            (segmentState cut) = Just (OInsertTag, next)) ->
          Either (MixedPacketRefusal actual (FS FZ)) (two : MixedPacketRead actual (FS FZ) ** RetainedFinish (mixedCoreRest two))
        continue next absent inserted = case evaluateExpected (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 2) next LFinishTag of
          Left (Left refused) => rejectCore (RejectedAction refused)
          Left (Right (seen ** mismatch)) => rejectCore (RejectedTag seen mismatch)
          Right (after ** checked) => case replayRequests (fst fixtureDictionaries) (snd fixtureDictionaries)
            after (drop 1 (nativeRequests (segmentRight cut))) of
            Left refusal => rejectCore (RejectedAfter after checked refusal)
            Right rest => case prependRetainedFinish next after checked (nativeRequests (segmentRight cut))
              (drop 1 (nativeRequests (segmentRight cut))) exactHead rest of
              (core ** retained) => case replayRequests (fst fixtureDictionaries) (snd fixtureDictionaries)
                (replayedEnd core) (nativeRequests (passageNewSuffix (reachedPassage actual))) of
                Left refusal => Left (MixedSuffixRefused {actual} {slot = FS FZ} cut next inserted core refusal)
                Right suffix => (Right (MkMixedPacketRead {actual} {slot = FS FZ} cut next absent inserted core suffix ** retained))
          where
            rejectCore : ReplayRejection (fst fixtureDictionaries) (snd fixtureDictionaries) next
              ((LAdvance 2, LFinishTag) :: drop 1 (nativeRequests (segmentRight cut))) ->
              Either (MixedPacketRefusal actual (FS FZ)) (two : MixedPacketRead actual (FS FZ) ** RetainedFinish (mixedCoreRest two))
            rejectCore refusal = Left (MixedCoreRefused {actual} {slot = FS FZ} cut next inserted
              (replace {p = ReplayRejection (fst fixtureDictionaries) (snd fixtureDictionaries) next} (sym exactHead) refusal))
