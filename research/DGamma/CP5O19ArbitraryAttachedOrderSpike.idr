module DGamma.CP5O19ArbitraryAttachedOrderSpike

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRankObservationSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.CP5O19CartesianSitePlanSpike
import DGamma.CP5O19OrdinalPlanSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianColumnsSpike
import DGamma.CP5O19CartesianLengthSpike
import DGamma.CP5O19CartesianNumericSpike
import DGamma.CP5O19ExpandedCartesianSpike
import DGamma.CP5O19ActualCartesianSpike
import DGamma.CP5O19ExpandedWholeSpike
import DGamma.CP5O19ExpandedCoreReachSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O19ExpandedControlRowSpike
import DGamma.CP5O19OneSidedColumnsSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19ReachedBlocksSpike
import DGamma.CP5O19WholeBlockSpike
import DGamma.CP5O19ExpandedAssemblySpike
import DGamma.CP5O19RootInputSeparationSpike
import DGamma.CP5O19ReachedDecompositionSpike
import DGamma.CP5O19SameChainAssemblySpike
import DGamma.CP5O19PaperBranchCompletenessSpike
import DGamma.CP5O19SanctionedOpeningGuardSpike
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.CP5O19GridCertificationSpike
import DGamma.CP5O19AttachedReachSpike
import DGamma.CP5O19OneSidedRootRowSpike
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.CP5O19CartesianWordRowSpike
import DGamma.CP5O19CartesianInsertionSpike
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.CP5O19MixedRowDispatcherSpike
import DGamma.CP5O19PairObservationSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import Data.Maybe
import DGamma.CP5O19UntouchedCoreSpike

%default total
%unbound_implicits off

||| Seal the actual column run and expose its equation at construction.
export
0 o19ObservedColumnsWholeAndRun :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, sourceLast : SystemState name key value world error} -> (source : Transitions first sourceLast) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (result : O19ExpandedColumns name key world error value protocol nameEq keyEq source
    (traceBeforeBlock (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)))
    (o19ActionWord (actorBlockTrace (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))))
    (o19ActionWord (actorBlockTrace (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))))
    (o19ActionWord (traceAfterBlock (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))))) ->
  (whole : O19WholeBlockUnconditionalObligation name key world error value nameEq keyEq protocol swap source blocks bundle safety unique **
    expandedRun whole = expandedColumns result)
o19ObservedColumnsWholeAndRun nameEq keyEq protocol swap source blocks bundle safety unique result =
  (MkO19WholeBlockUnconditionalObligation (expandedColumns result) count nonempty
    (o19WholeFromObservedChain nameEq keyEq protocol swap source blocks bundle safety
      (cursorTrace (columnCursor (expandedColumns result))) (cursorDerivation (columnCursor (expandedColumns result))) nonempty count localPlan) ** Refl)
  where
    0 leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorLeft swap) source
    leftBlock = decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)
    0 rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorRight swap) source
    rightBlock = decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)
    0 count : finiteAdjacentSwapNodeCount (cursorDerivation (columnCursor (expandedColumns result))) =
      actorBlockTransitionCount leftBlock * actorBlockTransitionCount rightBlock
    count = trans (columnNodeCount (expandedColumns result))
      (cong2 (*) (o19ActionWordLength (actorBlockTrace leftBlock)) (o19ActionWordLength (actorBlockTrace rightBlock)))
    0 nonempty : O19NonEmptyChain name key world error value protocol nameEq keyEq (cursorDerivation (columnCursor (expandedColumns result)))
    nonempty = o19ObserveNonEmptyChain (cursorDerivation (columnCursor (expandedColumns result))) (\zero => uninhabited (trans (sym count) zero))
    0 localPlan : BlockCrossingOriginPlan name key world error value protocol nameEq keyEq source leftBlock rightBlock
      (identityActionRegistrationReplayCorrespondence source) (cursorDerivation (columnCursor (expandedColumns result)))
      (o19GridPairs Z Z (actorBlockTransitionCount leftBlock) (actorBlockTransitionCount rightBlock))
    localPlan = o19LocalizeGlobalPlan leftBlock rightBlock
      (globalCrossingPlan (o19BuildGlobalOriginPlan (identityActionRegistrationReplayCorrespondence source) (o19IdentityOrdinalMap source)
        (cursorDerivation (columnCursor (expandedColumns result)))))
      (o19GridPairs Z Z (actorBlockTransitionCount leftBlock) (actorBlockTransitionCount rightBlock))
      (trans (o19ExpandedGlobalGrid leftBlock rightBlock (safetyBlocksOrdered safety) (safetyBlocksAdjacent safety) result)
        (sym (trans (o19GridPairsShift (transitionCount (traceBeforeBlock leftBlock)) (transitionCount (traceBeforeBlock rightBlock)) Z Z
          (actorBlockTransitionCount leftBlock) (actorBlockTransitionCount rightBlock))
          (cong2 (\a, b => o19GridPairs a b (actorBlockTransitionCount leftBlock) (actorBlockTransitionCount rightBlock))
            (plusZeroRightNeutral (transitionCount (traceBeforeBlock leftBlock))) (plusZeroRightNeutral (transitionCount (traceBeforeBlock rightBlock)))))))

||| Selected right attachment and selected left core on one measured column run.
export
0 o19MeasureSelectedAttachedPair :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {first, sourceLast : SystemState name key value world error} -> (source : Transitions first sourceLast) ->
  {left, right : name} ->
  (leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq left source) ->
  (rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq right source) ->
  (ordered : BlockBefore name key world error value nameEq keyEq source left right leftBlock rightBlock) ->
  transitionCount (betweenBlocks ordered) = 0 ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  ActorLifecycleCore nameEq left (blockBody leftBlock) ->
  (attached : O19SelectedAttachedBody name key world error value nameEq right left (blockBody rightBlock)) ->
  (columns : O19ExpandedColumns name key world error value protocol nameEq keyEq source (traceBeforeBlock leftBlock)
    (o19ActionWord (actorBlockTrace leftBlock)) (o19ActionWord (actorBlockTrace rightBlock)) (o19ActionWord (traceAfterBlock rightBlock))) ->
  (O19MeasuredBlock name key world error value nameEq keyEq right (cursorTrace (columnCursor (expandedColumns columns)))
    (transitionCount (traceBeforeBlock leftBlock)) (actorBlockTransitionCount rightBlock),
   O19MeasuredBlock name key world error value nameEq keyEq left (cursorTrace (columnCursor (expandedColumns columns)))
    (transitionCount (traceBeforeBlock leftBlock) + actorBlockTransitionCount rightBlock) (actorBlockTransitionCount leftBlock))
o19MeasureSelectedAttachedPair {left} {right} nameEq keyEq protocol source leftBlock rightBlock ordered adjacent bundle unique leftCore attached columns =
  consumeCut (o19ColumnLeftCut (traceBeforeBlock leftBlock) (o19ActionWord (actorBlockTrace leftBlock))
    (o19ActionWord (actorBlockTrace rightBlock)) (o19ActionWord (traceAfterBlock rightBlock)) run)
  where
    0 run : O19ColumnRun name key world error value protocol nameEq keyEq source (traceBeforeBlock leftBlock)
      (o19ActionWord (actorBlockTrace leftBlock)) (o19ActionWord (actorBlockTrace rightBlock)) (o19ActionWord (traceAfterBlock rightBlock))
    run = expandedColumns columns
    0 consumeCut : (cut : O19WordCut name key world error value (o19ActionWord (actorBlockTrace leftBlock))
      (o19ActionWord (traceAfterBlock rightBlock)) (columnRest run)) ->
      (O19MeasuredBlock name key world error value nameEq keyEq right (cursorTrace (columnCursor run))
        (transitionCount (traceBeforeBlock leftBlock)) (actorBlockTransitionCount rightBlock),
       O19MeasuredBlock name key world error value nameEq keyEq left (cursorTrace (columnCursor run))
        (transitionCount (traceBeforeBlock leftBlock) + actorBlockTransitionCount rightBlock) (actorBlockTransitionCount leftBlock))
    consumeCut cut = case o19ColumnCutAligned (traceBeforeBlock leftBlock) (o19ActionWord (actorBlockTrace leftBlock))
      (o19ActionWord (actorBlockTrace rightBlock)) (o19ActionWord (traceAfterBlock rightBlock)) run cut of
        (rightAligned, leftAligned, suffixAligned) =>
          ranges (o19BeginRangeObserved nameEq keyEq right (columnRight run) (o19ActionWord (blockBody rightBlock)) rightAligned (columnRightWord run))
            (o19BeginRangeObserved nameEq keyEq left (cutPrefix cut) (o19ActionWord (blockBody leftBlock)) leftAligned (cutLeftWord cut))
      where
        0 ranges : (rightRange : O19BeginRange name key world error value nameEq keyEq right (columnRight run) (o19ActionWord (blockBody rightBlock))) ->
          (leftRange : O19BeginRange name key world error value nameEq keyEq left (cutPrefix cut) (o19ActionWord (blockBody leftBlock))) ->
          (O19MeasuredBlock name key world error value nameEq keyEq right (cursorTrace (columnCursor run))
            (transitionCount (traceBeforeBlock leftBlock)) (actorBlockTransitionCount rightBlock),
           O19MeasuredBlock name key world error value nameEq keyEq left (cursorTrace (columnCursor run))
            (transitionCount (traceBeforeBlock leftBlock) + actorBlockTransitionCount rightBlock) (actorBlockTransitionCount leftBlock))
        ranges rightRange leftRange =
          case o19LocatedReachedGrammarCounts nameEq keyEq protocol right source (cursorTrace (columnCursor run)) (cursorDerivation (columnCursor run))
            bundle rightBlock (traceBeforeBlock leftBlock) (columnRight run) (columnRest run) (columnDecomposition run)
            rightRange rightGrammar rightEarlier rightLater of
              (rightStart, rightWidth) =>
                case o19LocatedReachedGrammarCounts nameEq keyEq protocol left source (cursorTrace (columnCursor run)) (cursorDerivation (columnCursor run))
                  bundle leftBlock (appendTransitions (traceBeforeBlock leftBlock) (columnRight run)) (cutPrefix cut) (cutSuffix cut) leftDecomposition
                  leftRange leftGrammar leftEarlier leftLater of
                    (leftStart, leftWidth) =>
                      (MkO19MeasuredBlock movedRightCore rightStart (trans rightWidth rightSize),
                       MkO19MeasuredBlock movedLeftCore (trans leftStart (trans (o19TransitionCountAppend (traceBeforeBlock leftBlock) (columnRight run))
                         (cong (transitionCount (traceBeforeBlock leftBlock) +) rightSize)))
                         (trans leftWidth (trans (cutLeftCount cut) (o19ActionWordLength (actorBlockTrace leftBlock)))))
          where
            0 rightSize : transitionCount (columnRight run) = actorBlockTransitionCount rightBlock
            rightSize = trans (sym (o19ActionWordLength (columnRight run))) (trans (cong length (columnRightWord run)) (o19ActionWordLength (actorBlockTrace rightBlock)))
            0 rightGrammar : ActorLifecycleOnly nameEq right (rangeBody rightRange)
            rightGrammar = o19ReplaySelectedAttachedBody nameEq keyEq protocol source leftBlock rightBlock ordered adjacent bundle unique attached columns rightRange
            0 rightEarlier : NoLifecycleBy right (traceBeforeBlock leftBlock)
            rightEarlier = fst (fst (o19ExpandedOutsideLifecycle leftBlock rightBlock ordered run cut))
            0 rightLater : NoLifecycleBy right (columnRest run)
            rightLater = snd (fst (o19ExpandedOutsideLifecycle leftBlock rightBlock ordered run cut))
            0 movedRightCore : LocatedOpenEpisodeBlock name key world error value nameEq keyEq right (cursorTrace (columnCursor run))
            movedRightCore = o19LocatedReachedFromGrammar nameEq keyEq protocol right source (cursorTrace (columnCursor run)) (cursorDerivation (columnCursor run))
              bundle rightBlock (traceBeforeBlock leftBlock) (columnRight run) (columnRest run) (columnDecomposition run) rightRange
              rightGrammar rightEarlier rightLater
            0 leftDecomposition : appendTransitions (appendTransitions (traceBeforeBlock leftBlock) (columnRight run))
              (appendTransitions (cutPrefix cut) (cutSuffix cut)) = cursorTrace (columnCursor run)
            leftDecomposition = trans (appendTransitionsAssociative (traceBeforeBlock leftBlock) (columnRight run)
              (appendTransitions (cutPrefix cut) (cutSuffix cut)))
              (o19ColumnCutDecomposition (traceBeforeBlock leftBlock) (o19ActionWord (actorBlockTrace leftBlock))
                (o19ActionWord (actorBlockTrace rightBlock)) (o19ActionWord (traceAfterBlock rightBlock)) run cut)
            0 leftEarlier : NoLifecycleBy left (appendTransitions (traceBeforeBlock leftBlock) (columnRight run))
            leftEarlier = fst (snd (o19ExpandedOutsideLifecycle leftBlock rightBlock ordered run cut))
            0 leftLater : NoLifecycleBy left (cutSuffix cut)
            leftLater = snd (snd (o19ExpandedOutsideLifecycle leftBlock rightBlock ordered run cut))
            0 leftGrammar : ActorLifecycleOnly nameEq left (rangeBody leftRange)
            leftGrammar =
              (ActorWithoutForcedRoots (rangeBody leftRange)
                (o19ReplayCoreGrammar nameEq keyEq protocol source (cursorTrace (columnCursor run)) (cursorDerivation (columnCursor run))
                  bundle (cursorBundle (columnCursor run)) unique left
                  (prefixToBlockOpening leftBlock) (blockBody leftBlock) (traceAfterBlock leftBlock)
                  (appendTransitions (appendTransitions (traceBeforeBlock leftBlock) (columnRight run))
                    (MoreTransitions (beginTransition (rangeOpening leftRange)) NoTransitions))
                  (rangeBody leftRange) (cutSuffix cut)
                  (trans (appendTransitionsAssociative (traceBeforeBlock leftBlock) (MoreTransitions (beginTransition (blockOpening leftBlock)) NoTransitions)
                    (appendTransitions (blockBody leftBlock) (traceAfterBlock leftBlock))) (blockDecomposition leftBlock))
                  (trans (appendTransitionsAssociative (appendTransitions (traceBeforeBlock leftBlock) (columnRight run))
                    (MoreTransitions (beginTransition (rangeOpening leftRange)) NoTransitions) (appendTransitions (rangeBody leftRange) (cutSuffix cut)))
                    (trans (cong (\part => appendTransitions (appendTransitions (traceBeforeBlock leftBlock) (columnRight run))
                      (appendTransitions part (cutSuffix cut))) (rangeDecomposition leftRange)) leftDecomposition))
                  (rangeBodyWord leftRange) leftCore))
            0 movedLeftCore : LocatedOpenEpisodeBlock name key world error value nameEq keyEq left (cursorTrace (columnCursor run))
            movedLeftCore = o19LocatedReachedFromGrammar nameEq keyEq protocol left source (cursorTrace (columnCursor run)) (cursorDerivation (columnCursor run))
              bundle leftBlock (appendTransitions (traceBeforeBlock leftBlock) (columnRight run)) (cutPrefix cut) (cutSuffix cut)
              leftDecomposition leftRange
              leftGrammar leftEarlier leftLater

||| Only untouched sites demand a core witness. Selected right stays attached.
export
0 o19MeasureOneSidedSiteFromCollateralCores :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, sourceLast : SystemState name key value world error} -> (source : Transitions first sourceLast) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (whole : O19WholeBlockUnconditionalObligation name key world error value nameEq keyEq protocol swap source blocks bundle safety unique) ->
  ((actor : name) -> (member : Elem actor (actorPrefix swap)) -> ActorLifecycleCore nameEq actor
    (blockBody (decomposedBlock blocks actor (o19CoreSourceSiteMember swap (safetyLeftInOrder safety) (safetyRightInOrder safety) (O19SiteBefore member))))) ->
  ((actor : name) -> (member : Elem actor (actorSuffix swap)) -> ActorLifecycleCore nameEq actor
    (blockBody (decomposedBlock blocks actor (o19CoreSourceSiteMember swap (safetyLeftInOrder safety) (safetyRightInOrder safety) (O19SiteAfter member))))) ->
  (O19MeasuredBlock name key world error value nameEq keyEq (actorRight swap) (cursorTrace (columnCursor (expandedRun whole)))
    (transitionCount (traceBeforeBlock (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))))
    (actorBlockTransitionCount (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))),
   O19MeasuredBlock name key world error value nameEq keyEq (actorLeft swap) (cursorTrace (columnCursor (expandedRun whole)))
    (transitionCount (traceBeforeBlock (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))) +
      actorBlockTransitionCount (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)))
    (actorBlockTransitionCount (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)))) ->
  {selected : name} -> (site : O19SwapSite (actorPrefix swap) (actorLeft swap) (actorRight swap) (actorSuffix swap) selected) ->
  O19MeasuredBlock name key world error value nameEq keyEq selected (cursorTrace (columnCursor (expandedRun whole)))
    (o19CoreTargetSiteStart swap blocks (safetyLeftInOrder safety) (safetyRightInOrder safety) site)
    (actorBlockTransitionCount (decomposedBlock blocks selected (o19CoreSourceSiteMember swap (safetyLeftInOrder safety) (safetyRightInOrder safety) site)))
o19MeasureOneSidedSiteFromCollateralCores nameEq keyEq protocol swap source blocks bundle safety unique whole beforeCore afterCore pair site =
  o19ChooseMeasuredSite swap blocks (safetyLeftInOrder safety) (safetyRightInOrder safety) pair beforeAt afterAt site
  where
    0 beforeAt : {selected : name} -> (member : Elem selected (actorPrefix swap)) ->
      O19MeasuredBlock name key world error value nameEq keyEq selected (cursorTrace (columnCursor (expandedRun whole)))
        (transitionCount (traceBeforeBlock (decomposedBlock blocks selected (o19CoreSourceSiteMember swap (safetyLeftInOrder safety) (safetyRightInOrder safety) (O19SiteBefore member)))))
        (actorBlockTransitionCount (decomposedBlock blocks selected (o19CoreSourceSiteMember swap (safetyLeftInOrder safety) (safetyRightInOrder safety) (O19SiteBefore member))))
    beforeAt {selected} member =
      o19ReachUntouchedCoreInFrame nameEq keyEq protocol source (cursorTrace (columnCursor (expandedRun whole)))
        (cursorDerivation (columnCursor (expandedRun whole))) bundle (cursorBundle (columnCursor (expandedRun whole))) unique
        (decomposedBlock blocks selected originalMember) (beforeCore selected member)
        (o19ExpandedUntouchedBeforeFrame (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))
          (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)) (safetyBlocksOrdered safety) (safetyBlocksAdjacent safety)
          (expandedRun whole) (decomposedBlock blocks selected originalMember)
          (decomposedBlocksFollowOrder blocks selected (actorLeft swap) originalMember (safetyLeftInOrder safety)
            (replace {p = BeforeIn selected (actorLeft swap)} (sym (actorBeforeExact swap))
              (o19BeforeAppendedSelected (actorPrefix swap) (actorLeft swap) (actorRight swap :: actorSuffix swap) member))))
      where
        0 originalMember : Elem selected sourceOrder
        originalMember = o19CoreSourceSiteMember swap (safetyLeftInOrder safety) (safetyRightInOrder safety) (O19SiteBefore member)
    0 afterAt : {selected : name} -> (member : Elem selected (actorSuffix swap)) ->
      O19MeasuredBlock name key world error value nameEq keyEq selected (cursorTrace (columnCursor (expandedRun whole)))
        (transitionCount (traceBeforeBlock (decomposedBlock blocks selected (o19CoreSourceSiteMember swap (safetyLeftInOrder safety) (safetyRightInOrder safety) (O19SiteAfter member)))))
        (actorBlockTransitionCount (decomposedBlock blocks selected (o19CoreSourceSiteMember swap (safetyLeftInOrder safety) (safetyRightInOrder safety) (O19SiteAfter member))))
    afterAt {selected} member =
      o19ReachUntouchedCoreInFrame nameEq keyEq protocol source (cursorTrace (columnCursor (expandedRun whole)))
        (cursorDerivation (columnCursor (expandedRun whole))) bundle (cursorBundle (columnCursor (expandedRun whole))) unique
        (decomposedBlock blocks selected originalMember) (afterCore selected member)
        (o19ExpandedUntouchedAfterFrame (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))
          (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)) (safetyBlocksOrdered safety) (safetyBlocksAdjacent safety)
          (expandedRun whole) (decomposedBlock blocks selected originalMember)
          (decomposedBlocksFollowOrder blocks (actorRight swap) selected (safetyRightInOrder safety) originalMember
            (replace {p = BeforeIn (actorRight swap) selected} (sym (actorBeforeExact swap))
              (o19BeforeInPrepend (actorPrefix swap) (BeforeThere {other = actorLeft swap} (BeforeHere member))))))
      where
        0 originalMember : Elem selected sourceOrder
        originalMember = o19CoreSourceSiteMember swap (safetyLeftInOrder safety) (safetyRightInOrder safety) (O19SiteAfter member)

||| Rebuild all mixed Located/BlockBefore fields, with no supplied target selector.
export
0 o19ReachedFromOneSidedAndCollateralCores :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, sourceLast : SystemState name key value world error} -> (source : Transitions first sourceLast) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (whole : O19WholeBlockUnconditionalObligation name key world error value nameEq keyEq protocol swap source blocks bundle safety unique) ->
  ((actor : name) -> (member : Elem actor (actorPrefix swap)) -> ActorLifecycleCore nameEq actor
    (blockBody (decomposedBlock blocks actor (o19CoreSourceSiteMember swap (safetyLeftInOrder safety) (safetyRightInOrder safety) (O19SiteBefore member))))) ->
  ((actor : name) -> (member : Elem actor (actorSuffix swap)) -> ActorLifecycleCore nameEq actor
    (blockBody (decomposedBlock blocks actor (o19CoreSourceSiteMember swap (safetyLeftInOrder safety) (safetyRightInOrder safety) (O19SiteAfter member))))) ->
  (pair : (O19MeasuredBlock name key world error value nameEq keyEq (actorRight swap) (cursorTrace (columnCursor (expandedRun whole)))
    (transitionCount (traceBeforeBlock (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))))
    (actorBlockTransitionCount (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))),
   O19MeasuredBlock name key world error value nameEq keyEq (actorLeft swap) (cursorTrace (columnCursor (expandedRun whole)))
    (transitionCount (traceBeforeBlock (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))) +
      actorBlockTransitionCount (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)))
    (actorBlockTransitionCount (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))))) ->
  O19ReachedUnconditionalObligation name key world error value nameEq keyEq protocol swap source blocks bundle safety unique whole
o19ReachedFromOneSidedAndCollateralCores nameEq keyEq protocol swap source blocks bundle safety unique whole beforeCore afterCore pair =
  MkO19ReachedUnconditionalObligation (\actor, member => measuredBlock (choose member))
    (\early, late, earlyIn, lateIn, order => physicalOrder (choose earlyIn) (choose lateIn)
      (o19CoreSiteBoundary nameEq keyEq protocol swap source blocks bundle safety (site earlyIn) (site lateIn) order))
  where
    0 site : {actor : name} -> Elem actor targetOrder -> O19SwapSite (actorPrefix swap) (actorLeft swap) (actorRight swap) (actorSuffix swap) actor
    site {actor} member = o19ClassifySwapSite (actorPrefix swap) (actorLeft swap) (actorRight swap) (actorSuffix swap)
      (replace {p = Elem actor} (actorAfterExact swap) member)
    0 choose : {actor : name} -> (member : Elem actor targetOrder) ->
      O19MeasuredBlock name key world error value nameEq keyEq actor (cursorTrace (columnCursor (expandedRun whole)))
        (o19CoreTargetSiteStart swap blocks (safetyLeftInOrder safety) (safetyRightInOrder safety) (site member))
        (actorBlockTransitionCount (decomposedBlock blocks actor (o19CoreSourceSiteMember swap (safetyLeftInOrder safety) (safetyRightInOrder safety) (site member))))
    choose member = o19MeasureOneSidedSiteFromCollateralCores nameEq keyEq protocol swap source blocks bundle safety unique whole beforeCore afterCore pair (site member)
    0 physicalOrder : {early, late : name} -> {earlyStart, earlyWidth, lateStart, lateWidth : Nat} ->
      (a : O19MeasuredBlock name key world error value nameEq keyEq early (cursorTrace (columnCursor (expandedRun whole))) earlyStart earlyWidth) ->
      (b : O19MeasuredBlock name key world error value nameEq keyEq late (cursorTrace (columnCursor (expandedRun whole))) lateStart lateWidth) ->
      LTE (earlyStart + earlyWidth) lateStart ->
      BlockBefore name key world error value nameEq keyEq (cursorTrace (columnCursor (expandedRun whole))) early late (measuredBlock a) (measuredBlock b)
    physicalOrder a b bound = o19BlockBeforeByCount (cursorTrace (columnCursor (expandedRun whole))) (measuredBlock a) (measuredBlock b)
      (replace {p = \ends => LTE (fst ends) (snd ends)}
        (sym (cong2 MkPair (trans (o19PrefixThroughCount (measuredBlock a)) (cong2 (+) (measuredStart a) (measuredWidth a))) (measuredStart b))) bound)

||| Arbitrary target order with an original right attachment and core-only
||| untouched ranges. The reached selector, mixed orders, and Whole come
||| from the very same expanded column run.
export
0 o19OperationalOneSidedAttachedCollateralCores :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, sourceLast : SystemState name key value world error} -> (source : Transitions first sourceLast) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  ((actor : name) -> (member : Elem actor (actorPrefix swap)) -> ActorLifecycleCore nameEq actor
    (blockBody (decomposedBlock blocks actor (o19CoreSourceSiteMember swap (safetyLeftInOrder safety) (safetyRightInOrder safety) (O19SiteBefore member))))) ->
  ((actor : name) -> (member : Elem actor (actorSuffix swap)) -> ActorLifecycleCore nameEq actor
    (blockBody (decomposedBlock blocks actor (o19CoreSourceSiteMember swap (safetyLeftInOrder safety) (safetyRightInOrder safety) (O19SiteAfter member))))) ->
  ActorLifecycleCore nameEq (actorLeft swap) (blockBody (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))) ->
  O19LocalLabels (O19OwnedPaperLabel (actorLeft swap)) (actorBlockTrace (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))) ->
  O19SelectedAttachedBody name key world error value nameEq (actorRight swap) (actorLeft swap)
    (blockBody (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) ->
  (O19AtMostOneExternalBlock nameEq (actorBlockTrace (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)))
      (actorBlockTrace (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))),
   OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks bundle safety)
o19OperationalOneSidedAttachedCollateralCores nameEq keyEq protocol swap source blocks bundle safety unique beforeCore afterCore leftCore leftLabels attached =
  (o19SanctionedCoreLeftOneExternal nameEq swap safety leftCore,
    finish (o19OneSidedSelectedColumns nameEq keyEq protocol swap source blocks bundle safety unique leftLabels attached))
  where
    0 leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorLeft swap) source
    leftBlock = decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)
    0 rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorRight swap) source
    rightBlock = decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)
    0 finish : (columns : O19ExpandedColumns name key world error value protocol nameEq keyEq source (traceBeforeBlock leftBlock)
      (o19ActionWord (actorBlockTrace leftBlock)) (o19ActionWord (actorBlockTrace rightBlock)) (o19ActionWord (traceAfterBlock rightBlock))) ->
      OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks bundle safety
    finish columns = case o19ObservedColumnsWholeAndRun nameEq keyEq protocol swap source blocks bundle safety unique columns of
      (whole ** sameRun) => o19ExpandedOperationalFromPackages nameEq keyEq protocol swap source blocks bundle safety unique whole
        (o19ReachedFromOneSidedAndCollateralCores nameEq keyEq protocol swap source blocks bundle safety unique whole beforeCore afterCore
          (replace {p = \run =>
            (O19MeasuredBlock name key world error value nameEq keyEq (actorRight swap) (cursorTrace (columnCursor run))
                (transitionCount (traceBeforeBlock leftBlock)) (actorBlockTransitionCount rightBlock),
             O19MeasuredBlock name key world error value nameEq keyEq (actorLeft swap) (cursorTrace (columnCursor run))
                (transitionCount (traceBeforeBlock leftBlock) + actorBlockTransitionCount rightBlock) (actorBlockTransitionCount leftBlock))}
            (sym sameRun) (o19MeasureSelectedAttachedPair nameEq keyEq protocol source leftBlock rightBlock (safetyBlocksOrdered safety)
              (safetyBlocksAdjacent safety) bundle unique leftCore attached columns)))
