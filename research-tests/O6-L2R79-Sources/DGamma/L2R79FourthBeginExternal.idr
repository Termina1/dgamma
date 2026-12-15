module DGamma.L2R79FourthBeginExternal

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

import DGamma.L2R18NativePassage
import DGamma.L2R75MixedPacketTape
import DGamma.L2R77MixedRootEdge
import DGamma.L2R79BeginPairPrefix
import DGamma.L2R79BeginOldSplit
import DGamma.L2R79BeginNewSplit
import DGamma.L2R79BeginContinuationWords

import DGamma.L2R70LifecycleInternal
import DGamma.L2R76PrefixAdjacentOrder
import DGamma.L2R79FourthBeginContinuations

%default total
%unbound_implicits off

||| Preserve the whole external orchestration word at the exact regrouped
||| cut. Both Begins are internal, and the two real Root labels agree.
export
0 fourthBeginExternal :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (three : MixedPacketRead actual (FS (FS FZ))) ->
  (two : MixedPacketRead actual (FS FZ)) -> (one : MixedPacketRead actual FZ) ->
  (left : RetainedFinish (mixedCoreRest two)) -> (right : RetainedBeginFinish (mixedCoreRest one)) ->
  (old : Transition (segmentState (mixedCut one)) (segmentState (mixedCut two))) ->
  (0 tailLink : segmentRight (mixedCut one) = MoreTransitions old (segmentRight (mixedCut two))) ->
  (0 label : transitionAction old = LBegin 2) ->
  SameExternalOrchestration (fst fixtureDictionaries) (mixedPacketTape two) (mixedPacketTape one)
fourthBeginExternal {actual} three two one left right old tailLink label =
  transportBoth (beginOldSplit (mixedCut one) two old tailLink) (beginNewSplit one right)
    (prefixAdjacentOrder (fst fixtureDictionaries) (beginPairPrefix actual (mixedCut one))
      old (mixedRootEdge two) (appendTransitions (replayedTape (mixedCoreRest two)) (replayedTape (mixedSuffix two)))
      (mixedRootEdge one) opening rt
      (OInsert (passageRoot (reachedPassage actual)) Root (passageComponent (reachedPassage actual)))
      Refl Refl (RootInsertStep Refl) (RootInsertStep Refl)
      (lifecycleInternal (fst fixtureDictionaries) old (cong isLifecycleAction label))
      (lifecycleInternal (fst fixtureDictionaries) opening Refl)
      (snd (fourthBeginContinuations three two one left right)))
  where
    0 opening : Transition (mixedInserted one) (retainedOpened right)
    opening = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 2) LBeginTag (retainedBeginCheck right)

    0 rt : Transitions (retainedOpened right) (replayedEnd (mixedSuffix one))
    rt = MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
      (LAdvance 2) LFinishTag (retainedNextCheck right))
      (appendTransitions (retainedControls right) (replayedTape (mixedSuffix one)))

    0 transportBoth : {l : Transitions first (replayedEnd (mixedSuffix two))} -> {r : Transitions first (replayedEnd (mixedSuffix one))} ->
      (0 eqLeft : l = mixedPacketTape two) -> (0 eqRight : r = mixedPacketTape one) ->
      SameExternalOrchestration (fst fixtureDictionaries) l r ->
      SameExternalOrchestration (fst fixtureDictionaries) (mixedPacketTape two) (mixedPacketTape one)
    transportBoth {r} eqLeft eqRight same = replace {p = SameExternalOrchestration (fst fixtureDictionaries) (mixedPacketTape two)} eqRight
      (replace {p = \tape => SameExternalOrchestration (fst fixtureDictionaries) tape r} eqLeft same)
