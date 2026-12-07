module DGamma.CP5O19UntouchedAttachedSpike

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

import DGamma.CP5O19ArbitraryAttachedOrderSpike

%default total
%unbound_implicits off

||| Native columns fix all absolute positions ahead of their first site.
export
0 o19ColumnPullStrictPrefix : (start, width, height, ordinal : Nat) -> LT ordinal start ->
  o19SitesPull (o19ColumnSites start width height) ordinal = ordinal
o19ColumnPullStrictPrefix start width Z ordinal bound = Refl
o19ColumnPullStrictPrefix start width (S height) ordinal bound =
  trans (o19SitesPullAppend (o19RowSites start width) (o19ColumnSites (S start) width height) ordinal)
    (trans (cong (o19SitesPull (o19RowSites start width)) (o19ColumnPullStrictPrefix (S start) width height ordinal (lteSuccRight bound)))
      (trans (o19RowSitesPull start width ordinal) (rowBefore start width ordinal bound)))
  where
    0 rowBefore : (point, w, index : Nat) -> LT index point -> o19RowPull point w index = index
    rowBefore Z w index bound = void (uninhabited bound)
    rowBefore (S point) w Z bound = Refl
    rowBefore (S point) w (S index) (LTESucc bound) = cong S (rowBefore point w index bound)

||| Native columns fix the suffix outside BOTH selected complete ranges.
export
0 o19ColumnPullAfterBand : (start, width, height, ordinal : Nat) -> LTE ((start + width) + height) ordinal ->
  o19SitesPull (o19ColumnSites start width height) ordinal = ordinal
o19ColumnPullAfterBand start width Z ordinal bound = Refl
o19ColumnPullAfterBand start width (S height) ordinal bound =
  trans (o19SitesPullAppend (o19RowSites start width) (o19ColumnSites (S start) width height) ordinal)
    (trans (cong (o19SitesPull (o19RowSites start width)) (o19ColumnPullAfterBand (S start) width height ordinal
      (replace {p = \base => LTE base ordinal} (sym (plusSuccRightSucc (start + width) height)) bound)))
      (trans (o19RowSitesPull start width ordinal) (rowBeyond start width ordinal
        (transitive (lteAddRight {m = height} (start + S width)) (replace {p = \base => LTE base ordinal}
          (trans (sym (plusSuccRightSucc (start + width) height)) (cong (+ height) (plusSuccRightSucc start width))) bound)))))
  where
    0 gapOver : (lower, upper : Nat) -> LTE lower upper -> (offset : Nat ** lower + offset = upper)
    gapOver Z upper LTEZero = (upper ** Refl)
    gapOver (S lower) (S upper) (LTESucc enough) = case gapOver lower upper enough of
      (offset ** split) => (offset ** cong S split)
    0 rowBeyond : (point, w, index : Nat) -> LTE (point + S w) index -> o19RowPull point w index = index
    rowBeyond point w index bound = case gapOver (point + S w) index bound of
      (offset ** split) => trans (cong (o19RowPull point w) (sym split)) (trans (o19RowPullBeyond point w offset) split)

||| Replay the untouched block grammar from the sanctioned original grammar
||| itself. The site equation concerns every absolute coordinate of the body,
||| not action-value membership. A nonempty tail starts with empty history.
export
0 o19ReplayUntouchedBodyGrammar :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {first, sourceLast, targetLast, a, b, c, d : SystemState name key value world error} ->
  (source : Transitions first sourceLast) -> (target : Transitions first targetLast) ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  (sourceBundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (targetBundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq target) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source -> (selected : name) ->
  (sourcePrefix : Transitions first a) -> (sourceBody : Transitions a b) -> (sourceSuffix : Transitions b sourceLast) ->
  (targetPrefix : Transitions first c) -> (targetBody : Transitions c d) -> (targetSuffix : Transitions d targetLast) ->
  appendTransitions sourcePrefix (appendTransitions sourceBody sourceSuffix) = source ->
  appendTransitions targetPrefix (appendTransitions targetBody targetSuffix) = target ->
  o19ActionWord targetBody = o19ActionWord sourceBody ->
  ((index : Nat) -> LT index (transitionCount targetBody) ->
    o19SitesPull (o19CrossingSites chain) (transitionCount targetPrefix + index) = transitionCount sourcePrefix + index) ->
  ActorLifecycleOnly nameEq selected sourceBody -> ActorLifecycleOnly nameEq selected targetBody
o19ReplayUntouchedBodyGrammar nameEq keyEq protocol source target chain sourceBundle targetBundle unique selected
  sourcePrefix _ sourceSuffix targetPrefix targetBody targetSuffix sourceExact targetExact words positions
  (ActorWithoutForcedRoots core grammar) =
    ActorWithoutForcedRoots targetBody (o19ReplayCoreGrammar nameEq keyEq protocol source target chain sourceBundle targetBundle unique selected
      sourcePrefix core sourceSuffix targetPrefix targetBody targetSuffix sourceExact targetExact words grammar)
o19ReplayUntouchedBodyGrammar nameEq keyEq protocol source target chain sourceBundle targetBundle unique selected
  sourcePrefix _ sourceSuffix targetPrefix targetBody targetSuffix sourceExact targetExact words positions
  (ActorWithForcedRoots core coreGrammar tail ordered) =
    consume (o19CutByWord (o19ActionWord core) (o19ActionWord tail) targetBody
      (trans words (o19ActionWordAppend core tail)))
  where
    0 consume : (cut : O19WordCut name key world error value (o19ActionWord core) (o19ActionWord tail) targetBody) ->
      ActorLifecycleOnly nameEq selected targetBody
    consume cut = replace {p = ActorLifecycleOnly nameEq selected} (cutDecomposition cut)
      (ActorWithForcedRoots (cutPrefix cut)
        (o19ReplayCoreGrammar nameEq keyEq protocol source target chain sourceBundle targetBundle unique selected
          sourcePrefix core (appendTransitions tail sourceSuffix)
          targetPrefix (cutPrefix cut) (appendTransitions (cutSuffix cut) targetSuffix)
          sourceCoreExact targetCoreExact (cutLeftWord cut) coreGrammar)
        (cutSuffix cut)
        (o19ReplayForcedBundle nameEq keyEq protocol source target chain sourceBundle targetBundle unique relocate
          (appendTransitions sourcePrefix core) tail sourceSuffix
          (appendTransitions targetPrefix (cutPrefix cut)) (cutSuffix cut) targetSuffix
          (trans (appendTransitionsAssociative sourcePrefix core (appendTransitions tail sourceSuffix)) sourceCoreExact)
          (trans (appendTransitionsAssociative targetPrefix (cutPrefix cut) (appendTransitions (cutSuffix cut) targetSuffix)) targetCoreExact)
          (cutRightWord cut) ordered))
      where
        0 sourceCoreExact : appendTransitions sourcePrefix (appendTransitions core (appendTransitions tail sourceSuffix)) = source
        sourceCoreExact = trans (cong (appendTransitions sourcePrefix) (sym (appendTransitionsAssociative core tail sourceSuffix))) sourceExact
        0 targetCoreExact : appendTransitions targetPrefix (appendTransitions (cutPrefix cut) (appendTransitions (cutSuffix cut) targetSuffix)) = target
        targetCoreExact = trans (cong (appendTransitions targetPrefix) (sym (appendTransitionsAssociative (cutPrefix cut) (cutSuffix cut) targetSuffix)))
          (trans (cong (\segment => appendTransitions targetPrefix (appendTransitions segment targetSuffix)) (cutDecomposition cut)) targetExact)
        0 coreCount : transitionCount (cutPrefix cut) = transitionCount core
        coreCount = trans (sym (o19ActionWordLength (cutPrefix cut)))
          (trans (cong length (cutLeftWord cut)) (o19ActionWordLength core))
        0 inside : LTE (transitionCount (cutPrefix cut)) (transitionCount targetBody)
        inside = replace {p = LTE (transitionCount (cutPrefix cut))}
          (trans (sym (o19TransitionCountAppend (cutPrefix cut) (cutSuffix cut))) (cong transitionCount (cutDecomposition cut)))
          (lteAddRight (transitionCount (cutPrefix cut)))
        0 relocate : {component : Component key value world error} ->
          AttachedRelease name key world error value nameEq selected core component ->
          AttachedRelease name key world error value nameEq selected (cutPrefix cut) component
        relocate original = DPair.fst (o19ReplayAttachedRelease nameEq keyEq protocol source target chain sourceBundle targetBundle unique
          sourcePrefix core (appendTransitions tail sourceSuffix)
          targetPrefix (cutPrefix cut) (appendTransitions (cutSuffix cut) targetSuffix)
          sourceCoreExact targetCoreExact coreCount (\index, bound => positions index (transitive bound inside)) original)

||| Cut the unchanged absolute collateral range on the actual reached trace.
export
0 o19ReachUntouchedGrammarInFrame :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {first, sourceLast, targetLast : SystemState name key value world error} ->
  (source : Transitions first sourceLast) -> (target : Transitions first targetLast) ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  (sourceBundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (targetBundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq target) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  {selected : name} -> (original : LocatedOpenEpisodeBlock name key world error value nameEq keyEq selected source) ->
  (frame : O19UntouchedWordFrame name key world error value nameEq keyEq selected target original) ->
  ((index : Nat) -> LT index (actorBlockTransitionCount original) ->
    o19SitesPull (o19CrossingSites chain) (transitionCount (traceBeforeBlock original) + index) =
      transitionCount (traceBeforeBlock original) + index) ->
  O19MeasuredBlock name key world error value nameEq keyEq selected target
    (transitionCount (traceBeforeBlock original)) (actorBlockTransitionCount original)
o19ReachUntouchedGrammarInFrame nameEq keyEq protocol source target chain sourceBundle targetBundle unique original frame unchanged =
  cutPrefixAt (o19CutByWord (untouchedBeforeWord frame) (o19ActionWord (actorBlockTrace original) ++ untouchedAfterWord frame)
    target (untouchedFrameWord frame))
  where
    0 cutPrefixAt : (prefixCut : O19WordCut name key world error value (untouchedBeforeWord frame)
      (o19ActionWord (actorBlockTrace original) ++ untouchedAfterWord frame) target) ->
      O19MeasuredBlock name key world error value nameEq keyEq selected target
        (transitionCount (traceBeforeBlock original)) (actorBlockTransitionCount original)
    cutPrefixAt prefixCut = cutBodyAt (o19CutByWord (o19ActionWord (actorBlockTrace original)) (untouchedAfterWord frame)
      (cutSuffix prefixCut) (cutRightWord prefixCut))
      where
        0 cutBodyAt : (bodyCut : O19WordCut name key world error value (o19ActionWord (actorBlockTrace original))
          (untouchedAfterWord frame) (cutSuffix prefixCut)) ->
          O19MeasuredBlock name key world error value nameEq keyEq selected target
            (transitionCount (traceBeforeBlock original)) (actorBlockTransitionCount original)
        cutBodyAt bodyCut = observe (o19BeginRangeObserved nameEq keyEq selected (cutPrefix bodyCut) (o19ActionWord (blockBody original))
          (fst (alignedAppendSplit (cutPrefix bodyCut) (cutSuffix bodyCut) (replace {p = AlignedTransitions name key world error value nameEq keyEq}
            (sym (cutDecomposition bodyCut)) (snd (alignedAppendSplit (cutPrefix prefixCut) (cutSuffix prefixCut)
              (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym (cutDecomposition prefixCut)) (replayAligned targetBundle)))))))
          (cutLeftWord bodyCut))
          where
            0 exact : appendTransitions (cutPrefix prefixCut) (appendTransitions (cutPrefix bodyCut) (cutSuffix bodyCut)) = target
            exact = trans (cong (appendTransitions (cutPrefix prefixCut)) (cutDecomposition bodyCut)) (cutDecomposition prefixCut)
            0 beforeCount : transitionCount (cutPrefix prefixCut) = transitionCount (traceBeforeBlock original)
            beforeCount = trans (cutLeftCount prefixCut) (untouchedFrameBeforeCount frame)
            0 noEarlier : NoLifecycleBy selected (cutPrefix prefixCut)
            noEarlier = o19NoLifecycleFromWord selected (cutPrefix prefixCut)
              (\action, member => untouchedFrameNoEarlier frame action (replace {p = Elem action} (cutLeftWord prefixCut) member))
            0 noLater : NoLifecycleBy selected (cutSuffix bodyCut)
            noLater = o19NoLifecycleFromWord selected (cutSuffix bodyCut)
              (\action, member => untouchedFrameNoLater frame action (replace {p = Elem action} (cutRightWord bodyCut) member))
            0 observe : (range : O19BeginRange name key world error value nameEq keyEq selected (cutPrefix bodyCut) (o19ActionWord (blockBody original))) ->
              O19MeasuredBlock name key world error value nameEq keyEq selected target
                (transitionCount (traceBeforeBlock original)) (actorBlockTransitionCount original)
            observe range = case o19LocatedReachedGrammarCounts nameEq keyEq protocol selected source target chain sourceBundle original
              (cutPrefix prefixCut) (cutPrefix bodyCut) (cutSuffix bodyCut) exact range grammar noEarlier noLater of
                (start, width) => MkO19MeasuredBlock
                  (o19LocatedReachedFromGrammar nameEq keyEq protocol selected source target chain sourceBundle original
                    (cutPrefix prefixCut) (cutPrefix bodyCut) (cutSuffix bodyCut) exact range grammar noEarlier noLater)
                  (trans start beforeCount) (trans width (trans (cutLeftCount bodyCut) (o19ActionWordLength (actorBlockTrace original))))
              where
                0 reachedEarlier : Transitions first (rangeStart range)
                reachedEarlier = appendTransitions (cutPrefix prefixCut) (MoreTransitions (beginTransition (rangeOpening range)) NoTransitions)
                0 reachedSplit : appendTransitions reachedEarlier (appendTransitions (rangeBody range) (cutSuffix bodyCut)) = target
                reachedSplit = trans (appendTransitionsAssociative (cutPrefix prefixCut) (MoreTransitions (beginTransition (rangeOpening range)) NoTransitions)
                  (appendTransitions (rangeBody range) (cutSuffix bodyCut)))
                  (trans (cong (\part => appendTransitions (cutPrefix prefixCut) (appendTransitions part (cutSuffix bodyCut))) (rangeDecomposition range)) exact)
                0 oldSplit : appendTransitions (prefixToBlockOpening original) (appendTransitions (blockBody original) (traceAfterBlock original)) = source
                oldSplit = trans (appendTransitionsAssociative (traceBeforeBlock original) (MoreTransitions (beginTransition (blockOpening original)) NoTransitions)
                  (appendTransitions (blockBody original) (traceAfterBlock original))) (blockDecomposition original)
                0 sourcePosition : (index : Nat) -> transitionCount (prefixToBlockOpening original) + index = transitionCount (traceBeforeBlock original) + S index
                sourcePosition index = trans (cong (+ index) (transitionPrefixLength (traceBeforeBlock original) (beginTransition (blockOpening original))))
                  (plusSuccRightSucc (transitionCount (traceBeforeBlock original)) index)
                0 targetPosition : (index : Nat) -> transitionCount reachedEarlier + index = transitionCount (traceBeforeBlock original) + S index
                targetPosition index = trans (cong (+ index) (transitionPrefixLength (cutPrefix prefixCut) (beginTransition (rangeOpening range))))
                  (trans (cong (\count => S count + index) beforeCount) (plusSuccRightSucc (transitionCount (traceBeforeBlock original)) index))
                0 bodyCount : transitionCount (rangeBody range) = transitionCount (blockBody original)
                bodyCount = trans (sym (o19ActionWordLength (rangeBody range)))
                  (trans (cong length (rangeBodyWord range)) (o19ActionWordLength (blockBody original)))
                0 bodyPositions : (index : Nat) -> LT index (transitionCount (rangeBody range)) ->
                  o19SitesPull (o19CrossingSites chain) (transitionCount reachedEarlier + index) = transitionCount (prefixToBlockOpening original) + index
                bodyPositions index bound = trans (cong (o19SitesPull (o19CrossingSites chain)) (targetPosition index))
                  (trans (unchanged (S index) (LTESucc (replace {p = LT index} bodyCount bound))) (sym (sourcePosition index)))
                0 grammar : ActorLifecycleOnly nameEq selected (rangeBody range)
                grammar = o19ReplayUntouchedBodyGrammar nameEq keyEq protocol source target chain sourceBundle targetBundle unique selected
                  (prefixToBlockOpening original) (blockBody original) (traceAfterBlock original)
                  reachedEarlier (rangeBody range) (cutSuffix bodyCut) oldSplit reachedSplit (rangeBodyWord range) bodyPositions (blockActorOnly original)

||| The complete collateral range precedes the selected left start, so its
||| preserved absolute coordinates are outside the first selected crossing.
0 o19UntouchedBeforeSites :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {selected, left, right : name} -> {first, last : SystemState name key value world error} ->
  (source : Transitions first last) ->
  (original : LocatedOpenEpisodeBlock name key world error value nameEq keyEq selected source) ->
  (leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq left source) ->
  (rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq right source) ->
  BlockBefore name key world error value nameEq keyEq source selected left original leftBlock ->
  (sites : List Nat) -> sites = o19ColumnSites (transitionCount (traceBeforeBlock leftBlock)) (actorBlockTransitionCount leftBlock) (actorBlockTransitionCount rightBlock) ->
  (index : Nat) -> LT index (actorBlockTransitionCount original) ->
  o19SitesPull sites (transitionCount (traceBeforeBlock original) + index) = transitionCount (traceBeforeBlock original) + index
o19UntouchedBeforeSites source original leftBlock rightBlock separated sites schedule index bounded =
  trans (cong (\plan => o19SitesPull plan (transitionCount (traceBeforeBlock original) + index)) schedule)
    (o19ColumnPullStrictPrefix (transitionCount (traceBeforeBlock leftBlock)) (actorBlockTransitionCount leftBlock) (actorBlockTransitionCount rightBlock)
      (transitionCount (traceBeforeBlock original) + index)
      (replace {p = \edge => LTE edge (transitionCount (traceBeforeBlock leftBlock))}
        (sym (plusSuccRightSucc (transitionCount (traceBeforeBlock original)) index))
        (transitive (plusLteMonotoneLeft (transitionCount (traceBeforeBlock original)) (S index) (actorBlockTransitionCount original) bounded)
          (replace {p = \edge => LTE edge (transitionCount (traceBeforeBlock leftBlock))}
            (o19PrefixThroughCount original) (o19OrderedBoundaryLTE source original leftBlock separated)))))

||| The complete collateral range follows the selected right end: the
||| original zero gap identifies the end of the actual two-block band.
0 o19UntouchedAfterSites :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {selected, left, right : name} -> {first, last : SystemState name key value world error} ->
  (source : Transitions first last) ->
  (original : LocatedOpenEpisodeBlock name key world error value nameEq keyEq selected source) ->
  (leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq left source) ->
  (rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq right source) ->
  (ordered : BlockBefore name key world error value nameEq keyEq source left right leftBlock rightBlock) ->
  transitionCount (betweenBlocks ordered) = 0 ->
  BlockBefore name key world error value nameEq keyEq source right selected rightBlock original ->
  (sites : List Nat) -> sites = o19ColumnSites (transitionCount (traceBeforeBlock leftBlock)) (actorBlockTransitionCount leftBlock) (actorBlockTransitionCount rightBlock) ->
  (index : Nat) -> LT index (actorBlockTransitionCount original) ->
  o19SitesPull sites (transitionCount (traceBeforeBlock original) + index) = transitionCount (traceBeforeBlock original) + index
o19UntouchedAfterSites source original leftBlock rightBlock ordered adjacent separated sites schedule index bounded =
  trans (cong (\plan => o19SitesPull plan (transitionCount (traceBeforeBlock original) + index)) schedule)
    (o19ColumnPullAfterBand (transitionCount (traceBeforeBlock leftBlock)) (actorBlockTransitionCount leftBlock) (actorBlockTransitionCount rightBlock)
      (transitionCount (traceBeforeBlock original) + index)
      (transitive (replace {p = \edge => LTE edge (transitionCount (traceBeforeBlock original))}
        (trans (o19PrefixThroughCount rightBlock) (cong (+ actorBlockTransitionCount rightBlock)
          (o19AdjacentBlockStartCount leftBlock rightBlock ordered adjacent)))
        (o19OrderedBoundaryLTE source rightBlock original separated)) (lteAddRight (transitionCount (traceBeforeBlock original)))))

||| Position-classified untouched ranges use their actual grammar, not a
||| caller-specified core, word, or reached selector.
export
0 o19MeasureOneSidedSiteFromNativeGrammar :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, sourceLast : SystemState name key value world error} -> (source : Transitions first sourceLast) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (whole : O19WholeBlockUnconditionalObligation name key world error value nameEq keyEq protocol swap source blocks bundle safety unique) ->
  (o19CrossingSites (cursorDerivation (columnCursor (expandedRun whole))) =
    o19ColumnSites (transitionCount (traceBeforeBlock (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))))
      (actorBlockTransitionCount (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)))
      (actorBlockTransitionCount (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)))) ->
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
o19MeasureOneSidedSiteFromNativeGrammar nameEq keyEq protocol swap source blocks bundle safety unique whole schedule pair site =
  o19ChooseMeasuredSite swap blocks (safetyLeftInOrder safety) (safetyRightInOrder safety) pair beforeAt afterAt site
  where
    0 beforeAt : {selected : name} -> (member : Elem selected (actorPrefix swap)) ->
      O19MeasuredBlock name key world error value nameEq keyEq selected (cursorTrace (columnCursor (expandedRun whole)))
        (transitionCount (traceBeforeBlock (decomposedBlock blocks selected (o19CoreSourceSiteMember swap (safetyLeftInOrder safety) (safetyRightInOrder safety) (O19SiteBefore member)))))
        (actorBlockTransitionCount (decomposedBlock blocks selected (o19CoreSourceSiteMember swap (safetyLeftInOrder safety) (safetyRightInOrder safety) (O19SiteBefore member))))
    beforeAt {selected} member =
      o19ReachUntouchedGrammarInFrame nameEq keyEq protocol source (cursorTrace (columnCursor (expandedRun whole)))
        (cursorDerivation (columnCursor (expandedRun whole))) bundle (cursorBundle (columnCursor (expandedRun whole))) unique
        (decomposedBlock blocks selected originalMember)
        (o19ExpandedUntouchedBeforeFrame (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))
          (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)) (safetyBlocksOrdered safety) (safetyBlocksAdjacent safety)
          (expandedRun whole) (decomposedBlock blocks selected originalMember)
          (decomposedBlocksFollowOrder blocks selected (actorLeft swap) originalMember (safetyLeftInOrder safety)
            (replace {p = BeforeIn selected (actorLeft swap)} (sym (actorBeforeExact swap))
              (o19BeforeAppendedSelected (actorPrefix swap) (actorLeft swap) (actorRight swap :: actorSuffix swap) member))))
        (o19UntouchedBeforeSites source (decomposedBlock blocks selected originalMember)
          (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))
          (decomposedBlocksFollowOrder blocks selected (actorLeft swap) originalMember (safetyLeftInOrder safety)
            (replace {p = BeforeIn selected (actorLeft swap)} (sym (actorBeforeExact swap))
              (o19BeforeAppendedSelected (actorPrefix swap) (actorLeft swap) (actorRight swap :: actorSuffix swap) member))) (o19CrossingSites (cursorDerivation (columnCursor (expandedRun whole)))) schedule)
      where
        0 originalMember : Elem selected sourceOrder
        originalMember = o19CoreSourceSiteMember swap (safetyLeftInOrder safety) (safetyRightInOrder safety) (O19SiteBefore member)
    0 afterAt : {selected : name} -> (member : Elem selected (actorSuffix swap)) ->
      O19MeasuredBlock name key world error value nameEq keyEq selected (cursorTrace (columnCursor (expandedRun whole)))
        (transitionCount (traceBeforeBlock (decomposedBlock blocks selected (o19CoreSourceSiteMember swap (safetyLeftInOrder safety) (safetyRightInOrder safety) (O19SiteAfter member)))))
        (actorBlockTransitionCount (decomposedBlock blocks selected (o19CoreSourceSiteMember swap (safetyLeftInOrder safety) (safetyRightInOrder safety) (O19SiteAfter member))))
    afterAt {selected} member =
      o19ReachUntouchedGrammarInFrame nameEq keyEq protocol source (cursorTrace (columnCursor (expandedRun whole)))
        (cursorDerivation (columnCursor (expandedRun whole))) bundle (cursorBundle (columnCursor (expandedRun whole))) unique
        (decomposedBlock blocks selected originalMember)
        (o19ExpandedUntouchedAfterFrame (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))
          (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)) (safetyBlocksOrdered safety) (safetyBlocksAdjacent safety)
          (expandedRun whole) (decomposedBlock blocks selected originalMember)
          (decomposedBlocksFollowOrder blocks (actorRight swap) selected (safetyRightInOrder safety) originalMember
            (replace {p = BeforeIn (actorRight swap) selected} (sym (actorBeforeExact swap))
              (o19BeforeInPrepend (actorPrefix swap) (BeforeThere {other = actorLeft swap} (BeforeHere member))))))
        (o19UntouchedAfterSites source (decomposedBlock blocks selected originalMember)
          (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))
          (safetyBlocksOrdered safety) (safetyBlocksAdjacent safety)
          (decomposedBlocksFollowOrder blocks (actorRight swap) selected (safetyRightInOrder safety) originalMember
            (replace {p = BeforeIn (actorRight swap) selected} (sym (actorBeforeExact swap))
              (o19BeforeInPrepend (actorPrefix swap) (BeforeThere {other = actorLeft swap} (BeforeHere member))))) (o19CrossingSites (cursorDerivation (columnCursor (expandedRun whole)))) schedule)
      where
        0 originalMember : Elem selected sourceOrder
        originalMember = o19CoreSourceSiteMember swap (safetyLeftInOrder safety) (safetyRightInOrder safety) (O19SiteAfter member)

||| Rebuild all mixed Located/BlockBefore fields, with no supplied target selector.
export
0 o19ReachedFromOneSidedNativeGrammar :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, sourceLast : SystemState name key value world error} -> (source : Transitions first sourceLast) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (whole : O19WholeBlockUnconditionalObligation name key world error value nameEq keyEq protocol swap source blocks bundle safety unique) ->
  (o19CrossingSites (cursorDerivation (columnCursor (expandedRun whole))) =
    o19ColumnSites (transitionCount (traceBeforeBlock (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))))
      (actorBlockTransitionCount (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)))
      (actorBlockTransitionCount (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)))) ->
  (pair : (O19MeasuredBlock name key world error value nameEq keyEq (actorRight swap) (cursorTrace (columnCursor (expandedRun whole)))
    (transitionCount (traceBeforeBlock (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))))
    (actorBlockTransitionCount (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))),
   O19MeasuredBlock name key world error value nameEq keyEq (actorLeft swap) (cursorTrace (columnCursor (expandedRun whole)))
    (transitionCount (traceBeforeBlock (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))) +
      actorBlockTransitionCount (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)))
    (actorBlockTransitionCount (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))))) ->
  O19ReachedUnconditionalObligation name key world error value nameEq keyEq protocol swap source blocks bundle safety unique whole
o19ReachedFromOneSidedNativeGrammar nameEq keyEq protocol swap source blocks bundle safety unique whole schedule pair =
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
    choose member = o19MeasureOneSidedSiteFromNativeGrammar nameEq keyEq protocol swap source blocks bundle safety unique whole schedule pair (site member)
    0 physicalOrder : {early, late : name} -> {earlyStart, earlyWidth, lateStart, lateWidth : Nat} ->
      (a : O19MeasuredBlock name key world error value nameEq keyEq early (cursorTrace (columnCursor (expandedRun whole))) earlyStart earlyWidth) ->
      (b : O19MeasuredBlock name key world error value nameEq keyEq late (cursorTrace (columnCursor (expandedRun whole))) lateStart lateWidth) ->
      LTE (earlyStart + earlyWidth) lateStart ->
      BlockBefore name key world error value nameEq keyEq (cursorTrace (columnCursor (expandedRun whole))) early late (measuredBlock a) (measuredBlock b)
    physicalOrder a b bound = o19BlockBeforeByCount (cursorTrace (columnCursor (expandedRun whole))) (measuredBlock a) (measuredBlock b)
      (replace {p = \ends => LTE (fst ends) (snd ends)}
        (sym (cong2 MkPair (trans (o19PrefixThroughCount (measuredBlock a)) (cong2 (+) (measuredStart a) (measuredWidth a))) (measuredStart b))) bound)

||| Arbitrary target order, with only the selected paper-left / attached-right
||| restrictions. Actual untouched production grammar and whole-trace order
||| are rebuilt from the same column computation.
export
0 o19OperationalOneSidedAttachedNativeGrammar :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, sourceLast : SystemState name key value world error} -> (source : Transitions first sourceLast) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  ActorLifecycleCore nameEq (actorLeft swap) (blockBody (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))) ->
  O19LocalLabels (O19OwnedPaperLabel (actorLeft swap)) (actorBlockTrace (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))) ->
  O19SelectedAttachedBody name key world error value nameEq (actorRight swap) (actorLeft swap)
    (blockBody (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) ->
  (O19AtMostOneExternalBlock nameEq (actorBlockTrace (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)))
      (actorBlockTrace (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))),
   OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks bundle safety)
o19OperationalOneSidedAttachedNativeGrammar nameEq keyEq protocol swap source blocks bundle safety unique leftCore leftLabels attached =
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
        (o19ReachedFromOneSidedNativeGrammar nameEq keyEq protocol swap source blocks bundle safety unique whole
          (trans (cong (\run => o19CrossingSites (cursorDerivation (columnCursor run))) sameRun)
            (trans (expandedColumnSites columns) (cong2 (o19ColumnSites (transitionCount (traceBeforeBlock leftBlock)))
              (o19ActionWordLength (actorBlockTrace leftBlock)) (o19ActionWordLength (actorBlockTrace rightBlock)))))
          (replace {p = \run =>
            (O19MeasuredBlock name key world error value nameEq keyEq (actorRight swap) (cursorTrace (columnCursor run))
                (transitionCount (traceBeforeBlock leftBlock)) (actorBlockTransitionCount rightBlock),
             O19MeasuredBlock name key world error value nameEq keyEq (actorLeft swap) (cursorTrace (columnCursor run))
                (transitionCount (traceBeforeBlock leftBlock) + actorBlockTransitionCount rightBlock) (actorBlockTransitionCount leftBlock))}
            (sym sameRun) (o19MeasureSelectedAttachedPair nameEq keyEq protocol source leftBlock rightBlock (safetyBlocksOrdered safety)
              (safetyBlocksAdjacent safety) bundle unique leftCore attached columns)))
