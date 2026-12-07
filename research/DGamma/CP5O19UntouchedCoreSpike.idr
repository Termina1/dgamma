module DGamma.CP5O19UntouchedCoreSpike

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRankObservationSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19GridCertificationSpike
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
import DGamma.CP5O19SameChainAssemblySpike
import DGamma.CP5O19AttachedReachSpike
import DGamma.CP5O19ReachedDecompositionSpike
import DGamma.CP5O19PaperBranchCompletenessSpike
import DGamma.CP5O19SanctionedOpeningGuardSpike
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The literal target word of the actual expanded run; no legacy
||| assumptions on the source pair or any untouched block.
export
0 o19ExpandedSwapWord :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {first, sourceLast, before : SystemState name key value world error} ->
  {source : Transitions first sourceLast} -> (earlier : Transitions first before) ->
  (leftWord, rightWord, suffixWord : List (Action name key value world error)) ->
  (run : O19ColumnRun name key world error value protocol nameEq keyEq source earlier leftWord rightWord suffixWord) ->
  o19ActionWord (cursorTrace (columnCursor run)) = o19ActionWord earlier ++ (rightWord ++ (leftWord ++ suffixWord))
o19ExpandedSwapWord earlier leftWord rightWord suffixWord run =
  trans (sym (cong o19ActionWord (columnDecomposition run)))
    (trans (o19ActionWordAppend earlier (appendTransitions (columnRight run) (columnRest run)))
      (cong (o19ActionWord earlier ++) (trans (o19ActionWordAppend (columnRight run) (columnRest run))
        (cong2 (++) (columnRightWord run) (columnRestWord run)))))

||| Only for exclusion predicates on an outside word: reinsert a witness
||| in the original order of the four adjacent subwords. This lemma is not
||| used to identify any physical occurrence or selected position.
export
0 o19SwapWordMember : {item : Type} -> {action : item} ->
  (prior, left, right, later : List item) ->
  Elem action (prior ++ (right ++ (left ++ later))) -> Elem action (prior ++ (left ++ (right ++ later)))
o19SwapWordMember prior left right later =
  o19ElemAppendCases prior (right ++ (left ++ later))
    (fst (o19ElemAppendInjections prior (left ++ (right ++ later))))
    (\inTail => snd (o19ElemAppendInjections prior (left ++ (right ++ later)))
      (o19ElemAppendCases right (left ++ later)
        (\inRight => snd (o19ElemAppendInjections left (right ++ later)) (fst (o19ElemAppendInjections right later) inRight))
        (o19ElemAppendCases left later (fst (o19ElemAppendInjections left (right ++ later)))
          (\inLater => snd (o19ElemAppendInjections left (right ++ later)) (snd (o19ElemAppendInjections right later) inLater))) inTail))

||| The original adjacent pair, with its zero native gap removed, gives
||| both bordering words as the literal concatenation at the source cut.
export
0 o19SourceAdjacentWords :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {left, right : name} ->
  {first, last : SystemState name key value world error} -> {source : Transitions first last} ->
  (leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq left source) ->
  (rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq right source) ->
  (ordered : BlockBefore name key world error value nameEq keyEq source left right leftBlock rightBlock) ->
  transitionCount (betweenBlocks ordered) = 0 ->
  (o19ActionWord (traceBeforeBlock rightBlock) = o19ActionWord (traceBeforeBlock leftBlock) ++ o19ActionWord (actorBlockTrace leftBlock),
   o19ActionWord (traceAfterBlock leftBlock) = o19ActionWord (actorBlockTrace rightBlock) ++ o19ActionWord (traceAfterBlock rightBlock))
o19SourceAdjacentWords leftBlock rightBlock ordered adjacent =
  (trans (o19OrderedBeforeWord leftBlock rightBlock ordered)
    (trans (cong (o19ActionWord (prefixThroughBlock leftBlock) ++) noGap)
      (trans (appendNilRightNeutral (o19ActionWord (prefixThroughBlock leftBlock))) (o19PrefixThroughWord leftBlock))),
   trans (o19OrderedAfterWord leftBlock rightBlock ordered) (cong (++ (o19ActionWord (actorBlockTrace rightBlock) ++ o19ActionWord (traceAfterBlock rightBlock))) noGap))
  where
    0 emptyWord : {a, b : SystemState name key value world error} -> (spine : Transitions a b) -> transitionCount spine = 0 ->
      o19ActionWord spine = []
    emptyWord NoTransitions zero = Refl
    emptyWord (MoreTransitions step rest) zero = void (uninhabited zero)
    0 noGap : o19ActionWord (betweenBlocks ordered) = []
    noGap = emptyWord (betweenBlocks ordered) adjacent

||| Exact collateral word frame; the cutter below obtains the two actual
||| reached native segments from these word equations on the same trace.
public export
record O19UntouchedWordFrame
  (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (keyEq : DecEq key) (selected : name)
  {first, sourceLast, targetLast : SystemState name key value world error}
  {source : Transitions first sourceLast} (target : Transitions first targetLast)
  (original : LocatedOpenEpisodeBlock name key world error value nameEq keyEq selected source) where
  constructor MkO19UntouchedWordFrame
  untouchedBeforeWord : List (Action name key value world error)
  untouchedAfterWord : List (Action name key value world error)
  0 untouchedFrameWord : o19ActionWord target = untouchedBeforeWord ++ (o19ActionWord (actorBlockTrace original) ++ untouchedAfterWord)
  0 untouchedFrameBeforeCount : length untouchedBeforeWord = transitionCount (traceBeforeBlock original)
  0 untouchedFrameNoEarlier : (action : Action name key value world error) -> Elem action untouchedBeforeWord ->
    isLifecycleAction action = True -> Not (actionOwner action = selected)
  0 untouchedFrameNoLater : (action : Action name key value world error) -> Elem action untouchedAfterWord ->
    isLifecycleAction action = True -> Not (actionOwner action = selected)

||| Exact physical word placement for an untouched block before the pair.
||| Outside-lifecycle is transported only in the flank that rotated.
export
0 o19ExpandedUntouchedBeforeFrame :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {first, last : SystemState name key value world error} -> {source : Transitions first last} ->
  {left, right, selected : name} ->
  (leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq left source) ->
  (rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq right source) ->
  (pair : BlockBefore name key world error value nameEq keyEq source left right leftBlock rightBlock) ->
  transitionCount (betweenBlocks pair) = 0 ->
  (run : O19ColumnRun name key world error value protocol nameEq keyEq source (traceBeforeBlock leftBlock)
    (o19ActionWord (actorBlockTrace leftBlock)) (o19ActionWord (actorBlockTrace rightBlock)) (o19ActionWord (traceAfterBlock rightBlock))) ->
  (untouched : LocatedOpenEpisodeBlock name key world error value nameEq keyEq selected source) ->
  (nearby : BlockBefore name key world error value nameEq keyEq source selected left untouched leftBlock) ->
  O19UntouchedWordFrame name key world error value nameEq keyEq selected (cursorTrace (columnCursor run)) untouched
o19ExpandedUntouchedBeforeFrame leftBlock rightBlock pair adjacent run untouched nearby =
  MkO19UntouchedWordFrame priorUntouched (gap ++ movedTail) placement (o19ActionWordLength (traceBeforeBlock untouched))
    (o19NoLifecycleWordMember selected (traceBeforeBlock untouched) (noEarlierLifecycle untouched))
    (\action, member => o19NoLifecycleWordMember selected (traceAfterBlock untouched) (noLaterLifecycle untouched) action
      (replace {p = Elem action} (sym originalFlank) (o19SwapWordMember gap leftWord rightWord suffixWord member)))
  where
    0 prefixWord : List (Action name key value world error)
    prefixWord = o19ActionWord (traceBeforeBlock leftBlock)
    0 leftWord : List (Action name key value world error)
    leftWord = o19ActionWord (actorBlockTrace leftBlock)
    0 rightWord : List (Action name key value world error)
    rightWord = o19ActionWord (actorBlockTrace rightBlock)
    0 suffixWord : List (Action name key value world error)
    suffixWord = o19ActionWord (traceAfterBlock rightBlock)
    0 gap : List (Action name key value world error)
    gap = o19ActionWord (betweenBlocks nearby)
    0 bodyUntouched : List (Action name key value world error)
    bodyUntouched = o19ActionWord (actorBlockTrace untouched)
    0 priorUntouched : List (Action name key value world error)
    priorUntouched = o19ActionWord (traceBeforeBlock untouched)
    0 movedTail : List (Action name key value world error)
    movedTail = rightWord ++ (leftWord ++ suffixWord)
    0 originalFlank : o19ActionWord (traceAfterBlock untouched) = gap ++ (leftWord ++ (rightWord ++ suffixWord))
    originalFlank = trans (o19OrderedAfterWord untouched leftBlock nearby)
      (cong (gap ++) (cong (leftWord ++) (snd (o19SourceAdjacentWords leftBlock rightBlock pair adjacent))))
    0 placement : o19ActionWord (cursorTrace (columnCursor run)) = priorUntouched ++ (bodyUntouched ++ (gap ++ movedTail))
    placement = trans (o19ExpandedSwapWord (traceBeforeBlock leftBlock) leftWord rightWord suffixWord run)
      (trans (cong (++ movedTail) (trans (o19OrderedBeforeWord untouched leftBlock nearby)
        (cong (++ gap) (o19PrefixThroughWord untouched))))
        (trans (sym (appendAssociative (priorUntouched ++ bodyUntouched) gap movedTail))
          (sym (appendAssociative priorUntouched bodyUntouched (gap ++ movedTail)))))

||| Exact physical word placement for an untouched block after the pair.
||| Outside-lifecycle is transported only in the flank that rotated.
export
0 o19ExpandedUntouchedAfterFrame :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {first, last : SystemState name key value world error} -> {source : Transitions first last} ->
  {left, right, selected : name} ->
  (leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq left source) ->
  (rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq right source) ->
  (pair : BlockBefore name key world error value nameEq keyEq source left right leftBlock rightBlock) ->
  transitionCount (betweenBlocks pair) = 0 ->
  (run : O19ColumnRun name key world error value protocol nameEq keyEq source (traceBeforeBlock leftBlock)
    (o19ActionWord (actorBlockTrace leftBlock)) (o19ActionWord (actorBlockTrace rightBlock)) (o19ActionWord (traceAfterBlock rightBlock))) ->
  (untouched : LocatedOpenEpisodeBlock name key world error value nameEq keyEq selected source) ->
  (nearby : BlockBefore name key world error value nameEq keyEq source right selected rightBlock untouched) ->
  O19UntouchedWordFrame name key world error value nameEq keyEq selected (cursorTrace (columnCursor run)) untouched
o19ExpandedUntouchedAfterFrame leftBlock rightBlock pair adjacent run untouched nearby =
  MkO19UntouchedWordFrame (prefixWord ++ (rightWord ++ (leftWord ++ gap))) suffixUntouched placement beforeLength
    (\action, member => o19NoLifecycleWordMember selected (traceBeforeBlock untouched) (noEarlierLifecycle untouched) action
      (replace {p = Elem action} (sym originalFlank) (o19SwapWordMember prefixWord leftWord rightWord gap member)))
    (o19NoLifecycleWordMember selected (traceAfterBlock untouched) (noLaterLifecycle untouched))
  where
    0 prefixWord : List (Action name key value world error)
    prefixWord = o19ActionWord (traceBeforeBlock leftBlock)
    0 leftWord : List (Action name key value world error)
    leftWord = o19ActionWord (actorBlockTrace leftBlock)
    0 rightWord : List (Action name key value world error)
    rightWord = o19ActionWord (actorBlockTrace rightBlock)
    0 suffixWord : List (Action name key value world error)
    suffixWord = o19ActionWord (traceAfterBlock rightBlock)
    0 gap : List (Action name key value world error)
    gap = o19ActionWord (betweenBlocks nearby)
    0 bodyUntouched : List (Action name key value world error)
    bodyUntouched = o19ActionWord (actorBlockTrace untouched)
    0 suffixUntouched : List (Action name key value world error)
    suffixUntouched = o19ActionWord (traceAfterBlock untouched)
    0 originalFlank : o19ActionWord (traceBeforeBlock untouched) = prefixWord ++ (leftWord ++ (rightWord ++ gap))
    originalFlank = trans (o19OrderedBeforeWord rightBlock untouched nearby)
      (trans (cong (++ gap) (trans (o19PrefixThroughWord rightBlock)
        (cong (++ rightWord) (fst (o19SourceAdjacentWords leftBlock rightBlock pair adjacent)))))
        (trans (sym (appendAssociative (prefixWord ++ leftWord) rightWord gap))
          (sym (appendAssociative prefixWord leftWord (rightWord ++ gap)))))
    0 beforeLength : length (prefixWord ++ (rightWord ++ (leftWord ++ gap))) = transitionCount (traceBeforeBlock untouched)
    beforeLength = trans (lengthSwap prefixWord leftWord rightWord gap)
      (trans (sym (cong length originalFlank)) (o19ActionWordLength (traceBeforeBlock untouched)))
      where
        0 lengthSwap : {item : Type} -> (prior, leftPart, rightPart, rest : List item) ->
          length (prior ++ (rightPart ++ (leftPart ++ rest))) = length (prior ++ (leftPart ++ (rightPart ++ rest)))
        lengthSwap prior leftPart rightPart rest = trans (o19ListLengthAppend prior (rightPart ++ (leftPart ++ rest)))
          (trans (cong (length prior +) middle) (sym (o19ListLengthAppend prior (leftPart ++ (rightPart ++ rest)))))
          where
            0 inner : (a, b : List item) -> length (a ++ (b ++ rest)) = (length a + length b) + length rest
            inner a b = trans (o19ListLengthAppend a (b ++ rest))
              (trans (cong (length a +) (o19ListLengthAppend b rest)) (plusAssociative (length a) (length b) (length rest)))
            0 middle : length (rightPart ++ (leftPart ++ rest)) = length (leftPart ++ (rightPart ++ rest))
            middle = trans (inner rightPart leftPart)
              (trans (cong (+ length rest) (plusCommutative (length rightPart) (length leftPart))) (sym (inner leftPart rightPart)))
    0 placement : o19ActionWord (cursorTrace (columnCursor run)) =
      (prefixWord ++ (rightWord ++ (leftWord ++ gap))) ++ (bodyUntouched ++ suffixUntouched)
    placement = trans (o19ExpandedSwapWord (traceBeforeBlock leftBlock) leftWord rightWord suffixWord run)
      (trans (cong (\tail => prefixWord ++ (rightWord ++ (leftWord ++ tail))) (o19OrderedAfterWord rightBlock untouched nearby))
        (trans (cong (\tail => prefixWord ++ (rightWord ++ tail)) (appendAssociative leftWord gap (bodyUntouched ++ suffixUntouched)))
          (trans (cong (prefixWord ++) (appendAssociative rightWord (leftWord ++ gap) (bodyUntouched ++ suffixUntouched)))
            (appendAssociative prefixWord (rightWord ++ (leftWord ++ gap)) (bodyUntouched ++ suffixUntouched)))))

||| A located block and its absolute interval, on the very same trace.
public export
record O19MeasuredBlock
  (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (keyEq : DecEq key) (selected : name)
  {first, last : SystemState name key value world error} (trace : Transitions first last)
  (start, width : Nat) where
  constructor MkO19MeasuredBlock
  measuredBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq selected trace
  0 measuredStart : transitionCount (traceBeforeBlock measuredBlock) = start
  0 measuredWidth : actorBlockTransitionCount measuredBlock = width

||| From checked cuts, obtain the full core-only location, installedness,
||| outside-lifecycle, final activity, and exact counts simultaneously.
export
0 o19MeasureReachedCore :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) -> (selected : name) ->
  {first, sourceLast, targetLast, before, rangeEnd : SystemState name key value world error} ->
  (source : Transitions first sourceLast) -> (target : Transitions first targetLast) ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  (sourceBundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (targetBundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq target) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq selected source) ->
  ActorLifecycleCore nameEq selected (blockBody block) ->
  (earlier : Transitions first before) -> (middle : Transitions before rangeEnd) -> (later : Transitions rangeEnd targetLast) ->
  (exact : appendTransitions earlier (appendTransitions middle later) = target) ->
  (range : O19BeginRange name key world error value nameEq keyEq selected middle (o19ActionWord (blockBody block))) ->
  NoLifecycleBy selected earlier -> NoLifecycleBy selected later ->
  O19MeasuredBlock name key world error value nameEq keyEq selected target (transitionCount earlier) (transitionCount middle)
o19MeasureReachedCore nameEq keyEq protocol selected source target chain sourceBundle targetBundle unique block core earlier middle later exact range noEarlier noLater =
  measure (ActorWithoutForcedRoots (rangeBody range) (o19ReplayCoreGrammar nameEq keyEq protocol source target chain sourceBundle targetBundle unique selected
    (prefixToBlockOpening block) (blockBody block) (traceAfterBlock block)
    (appendTransitions earlier (MoreTransitions (beginTransition (rangeOpening range)) NoTransitions)) (rangeBody range) later
    (trans (appendTransitionsAssociative (traceBeforeBlock block) (MoreTransitions (beginTransition (blockOpening block)) NoTransitions)
      (appendTransitions (blockBody block) (traceAfterBlock block))) (blockDecomposition block))
    (trans (appendTransitionsAssociative earlier (MoreTransitions (beginTransition (rangeOpening range)) NoTransitions)
      (appendTransitions (rangeBody range) later))
      (trans (cong (\segment => appendTransitions earlier (appendTransitions segment later)) (rangeDecomposition range)) exact))
    (rangeBodyWord range) core))
  where
    0 measure : (grammar : ActorLifecycleOnly nameEq selected (rangeBody range)) ->
      O19MeasuredBlock name key world error value nameEq keyEq selected target (transitionCount earlier) (transitionCount middle)
    measure grammar = case o19LocatedReachedGrammarCounts nameEq keyEq protocol selected source target chain
      sourceBundle block earlier middle later exact range grammar noEarlier noLater of
        (start, width) => MkO19MeasuredBlock
          (o19LocatedReachedFromGrammar nameEq keyEq protocol selected source target chain sourceBundle block earlier middle later exact range grammar noEarlier noLater)
          start width

||| Cut around the original block word in the actual reached trace. Native
||| suffix replay may change states: no original suffix state is identified
||| with the reached one, and child controls are re-inverted on the new cuts.
export
0 o19ReachUntouchedCoreInFrame :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {first, sourceLast, targetLast : SystemState name key value world error} ->
  (source : Transitions first sourceLast) -> (target : Transitions first targetLast) ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  (sourceBundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (targetBundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq target) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  {selected : name} -> (original : LocatedOpenEpisodeBlock name key world error value nameEq keyEq selected source) ->
  ActorLifecycleCore nameEq selected (blockBody original) ->
  (frame : O19UntouchedWordFrame name key world error value nameEq keyEq selected target original) ->
  O19MeasuredBlock name key world error value nameEq keyEq selected target
    (transitionCount (traceBeforeBlock original)) (actorBlockTransitionCount original)
o19ReachUntouchedCoreInFrame nameEq keyEq protocol source target chain sourceBundle targetBundle unique original core frame =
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
        cutBodyAt bodyCut = case o19MeasureReachedCore nameEq keyEq protocol selected source target chain sourceBundle targetBundle unique original core
          (cutPrefix prefixCut) (cutPrefix bodyCut) (cutSuffix bodyCut)
          (trans (cong (appendTransitions (cutPrefix prefixCut)) (cutDecomposition bodyCut)) (cutDecomposition prefixCut))
          (o19BeginRangeObserved nameEq keyEq selected (cutPrefix bodyCut) (o19ActionWord (blockBody original))
            (fst (alignedAppendSplit (cutPrefix bodyCut) (cutSuffix bodyCut) (replace {p = AlignedTransitions name key world error value nameEq keyEq}
              (sym (cutDecomposition bodyCut)) (snd (alignedAppendSplit (cutPrefix prefixCut) (cutSuffix prefixCut)
                (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym (cutDecomposition prefixCut)) (replayAligned targetBundle)))))))
            (cutLeftWord bodyCut))
          (o19NoLifecycleFromWord selected (cutPrefix prefixCut)
            (\action, member => untouchedFrameNoEarlier frame action (replace {p = Elem action} (cutLeftWord prefixCut) member)))
          (o19NoLifecycleFromWord selected (cutSuffix bodyCut)
            (\action, member => untouchedFrameNoLater frame action (replace {p = Elem action} (cutRightWord bodyCut) member))) of
              MkO19MeasuredBlock reached start width => MkO19MeasuredBlock reached
                (trans start (trans (cutLeftCount prefixCut) (untouchedFrameBeforeCount frame)))
                (trans width (trans (cutLeftCount bodyCut) (o19ActionWordLength (actorBlockTrace original))))

||| Both selected measured core ranges, obtained from the same existing
||| native column run as the untouched blocks.  Right begins at old left;
||| left follows it immediately, and each keeps its original width.
export
0 o19ReachedSelectedMeasured :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {first, sourceLast : SystemState name key value world error} -> (source : Transitions first sourceLast) ->
  {left, right : name} ->
  (leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq left source) ->
  (rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq right source) ->
  (ordered : BlockBefore name key world error value nameEq keyEq source left right leftBlock rightBlock) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  ActorLifecycleCore nameEq left (blockBody leftBlock) -> ActorLifecycleCore nameEq right (blockBody rightBlock) ->
  (run : O19ColumnRun name key world error value protocol nameEq keyEq source (traceBeforeBlock leftBlock)
    (o19ActionWord (actorBlockTrace leftBlock)) (o19ActionWord (actorBlockTrace rightBlock)) (o19ActionWord (traceAfterBlock rightBlock))) ->
  (O19MeasuredBlock name key world error value nameEq keyEq right (cursorTrace (columnCursor run))
    (transitionCount (traceBeforeBlock leftBlock)) (actorBlockTransitionCount rightBlock),
   O19MeasuredBlock name key world error value nameEq keyEq left (cursorTrace (columnCursor run))
    (transitionCount (traceBeforeBlock leftBlock) + actorBlockTransitionCount rightBlock) (actorBlockTransitionCount leftBlock))
o19ReachedSelectedMeasured nameEq keyEq protocol source leftBlock rightBlock ordered bundle unique leftCore rightCore run =
  consume (o19ColumnLeftCut (traceBeforeBlock leftBlock) (o19ActionWord (actorBlockTrace leftBlock))
    (o19ActionWord (actorBlockTrace rightBlock)) (o19ActionWord (traceAfterBlock rightBlock)) run)
  where
    0 rightSize : transitionCount (columnRight run) = actorBlockTransitionCount rightBlock
    rightSize = trans (sym (o19ActionWordLength (columnRight run))) (trans (cong length (columnRightWord run))
      (o19ActionWordLength (actorBlockTrace rightBlock)))
    0 consume : (cut : O19WordCut name key world error value (o19ActionWord (actorBlockTrace leftBlock))
      (o19ActionWord (traceAfterBlock rightBlock)) (columnRest run)) ->
      (O19MeasuredBlock name key world error value nameEq keyEq right (cursorTrace (columnCursor run))
        (transitionCount (traceBeforeBlock leftBlock)) (actorBlockTransitionCount rightBlock),
       O19MeasuredBlock name key world error value nameEq keyEq left (cursorTrace (columnCursor run))
        (transitionCount (traceBeforeBlock leftBlock) + actorBlockTransitionCount rightBlock) (actorBlockTransitionCount leftBlock))
    consume cut = case o19ColumnCutAligned (traceBeforeBlock leftBlock) (o19ActionWord (actorBlockTrace leftBlock))
      (o19ActionWord (actorBlockTrace rightBlock)) (o19ActionWord (traceAfterBlock rightBlock)) run cut of
        (rightAligned, leftAligned, _) =>
          case o19MeasureReachedCore nameEq keyEq protocol right source (cursorTrace (columnCursor run)) (cursorDerivation (columnCursor run))
            bundle (cursorBundle (columnCursor run)) unique rightBlock rightCore
            (traceBeforeBlock leftBlock) (columnRight run) (columnRest run) (columnDecomposition run)
            (o19BeginRangeObserved nameEq keyEq right (columnRight run) (o19ActionWord (blockBody rightBlock)) rightAligned (columnRightWord run))
            (fst (fst (o19ExpandedOutsideLifecycle leftBlock rightBlock ordered run cut)))
            (snd (fst (o19ExpandedOutsideLifecycle leftBlock rightBlock ordered run cut))) of
              MkO19MeasuredBlock movedRight rightStart rightWidth =>
                case o19MeasureReachedCore nameEq keyEq protocol left source (cursorTrace (columnCursor run)) (cursorDerivation (columnCursor run))
                  bundle (cursorBundle (columnCursor run)) unique leftBlock leftCore
                  (appendTransitions (traceBeforeBlock leftBlock) (columnRight run)) (cutPrefix cut) (cutSuffix cut)
                  (trans (appendTransitionsAssociative (traceBeforeBlock leftBlock) (columnRight run) (appendTransitions (cutPrefix cut) (cutSuffix cut)))
                    (o19ColumnCutDecomposition (traceBeforeBlock leftBlock) (o19ActionWord (actorBlockTrace leftBlock))
                      (o19ActionWord (actorBlockTrace rightBlock)) (o19ActionWord (traceAfterBlock rightBlock)) run cut))
                  (o19BeginRangeObserved nameEq keyEq left (cutPrefix cut) (o19ActionWord (blockBody leftBlock)) leftAligned (cutLeftWord cut))
                  (fst (snd (o19ExpandedOutsideLifecycle leftBlock rightBlock ordered run cut)))
                  (snd (snd (o19ExpandedOutsideLifecycle leftBlock rightBlock ordered run cut))) of
                    MkO19MeasuredBlock movedLeft leftStart leftWidth =>
                      (MkO19MeasuredBlock movedRight rightStart (trans rightWidth rightSize),
                       MkO19MeasuredBlock movedLeft (trans leftStart (trans (o19TransitionCountAppend (traceBeforeBlock leftBlock) (columnRight run))
                         (cong (transitionCount (traceBeforeBlock leftBlock) +) rightSize)))
                         (trans leftWidth (trans (cutLeftCount cut) (o19ActionWordLength (actorBlockTrace leftBlock)))))

||| Translate a target *position* into its original membership. The two
||| selected positions use the sanctioned members, not a search by name.
export
0 o19CoreSourceSiteMember : {name : Type} -> {sourceOrder, targetOrder : List name} ->
  (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  Elem (actorLeft swap) sourceOrder -> Elem (actorRight swap) sourceOrder ->
  {selected : name} -> O19SwapSite (actorPrefix swap) (actorLeft swap) (actorRight swap) (actorSuffix swap) selected ->
  Elem selected sourceOrder
o19CoreSourceSiteMember swap leftIn rightIn (O19SiteBefore member) =
  replace {p = Elem _} (sym (actorBeforeExact swap))
    (fst (o19ElemAppendInjections (actorPrefix swap) (actorLeft swap :: actorRight swap :: actorSuffix swap)) member)
o19CoreSourceSiteMember swap leftIn rightIn O19SiteRight = rightIn
o19CoreSourceSiteMember swap leftIn rightIn O19SiteLeft = leftIn
o19CoreSourceSiteMember swap leftIn rightIn (O19SiteAfter member) =
  replace {p = Elem _} (sym (actorBeforeExact swap))
    (snd (o19ElemAppendInjections (actorPrefix swap) (actorLeft swap :: actorRight swap :: actorSuffix swap)) (There (There member)))

||| The collateral positions stay fixed; the two selected absolute starts
||| are computed from the actual original left start and right width.
export
0 o19CoreTargetSiteStart :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {sourceOrder, targetOrder : List name} ->
  (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (leftIn : Elem (actorLeft swap) sourceOrder) -> (rightIn : Elem (actorRight swap) sourceOrder) ->
  {selected : name} -> (site : O19SwapSite (actorPrefix swap) (actorLeft swap) (actorRight swap) (actorSuffix swap) selected) -> Nat
o19CoreTargetSiteStart swap blocks leftIn rightIn (O19SiteBefore member) =
  transitionCount (traceBeforeBlock (decomposedBlock blocks _ (o19CoreSourceSiteMember swap leftIn rightIn (O19SiteBefore member))))
o19CoreTargetSiteStart swap blocks leftIn rightIn O19SiteRight =
  transitionCount (traceBeforeBlock (decomposedBlock blocks (actorLeft swap) leftIn))
o19CoreTargetSiteStart swap blocks leftIn rightIn O19SiteLeft =
  transitionCount (traceBeforeBlock (decomposedBlock blocks (actorLeft swap) leftIn)) + actorBlockTransitionCount (decomposedBlock blocks (actorRight swap) rightIn)
o19CoreTargetSiteStart swap blocks leftIn rightIn (O19SiteAfter member) =
  transitionCount (traceBeforeBlock (decomposedBlock blocks _ (o19CoreSourceSiteMember swap leftIn rightIn (O19SiteAfter member))))

||| Complete positional selection of the reached blocks. The selected pair
||| is produced once, and unrelated core ranges are rebuilt from their own
||| original blocks and actual before/after cuts on that same trace.
export
0 o19MeasureCoreAtSite :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, sourceLast : SystemState name key value world error} -> (source : Transitions first sourceLast) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (whole : O19WholeBlockUnconditionalObligation name key world error value nameEq keyEq protocol swap source blocks bundle safety unique) ->
  ((actor : name) -> (member : Elem actor sourceOrder) -> ActorLifecycleCore nameEq actor (blockBody (decomposedBlock blocks actor member))) ->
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
o19MeasureCoreAtSite nameEq keyEq protocol swap source blocks bundle safety unique whole allCore pair O19SiteRight = fst pair
o19MeasureCoreAtSite nameEq keyEq protocol swap source blocks bundle safety unique whole allCore pair O19SiteLeft = snd pair
o19MeasureCoreAtSite {selected} nameEq keyEq protocol swap source blocks bundle safety unique whole allCore pair (O19SiteBefore member) =
  o19ReachUntouchedCoreInFrame nameEq keyEq protocol source (cursorTrace (columnCursor (expandedRun whole)))
    (cursorDerivation (columnCursor (expandedRun whole))) bundle (cursorBundle (columnCursor (expandedRun whole))) unique
    (decomposedBlock blocks selected originalMember) (allCore selected originalMember)
    (o19ExpandedUntouchedBeforeFrame (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))
      (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)) (safetyBlocksOrdered safety) (safetyBlocksAdjacent safety)
      (expandedRun whole) (decomposedBlock blocks selected originalMember)
      (decomposedBlocksFollowOrder blocks selected (actorLeft swap) originalMember (safetyLeftInOrder safety)
        (replace {p = BeforeIn selected (actorLeft swap)} (sym (actorBeforeExact swap))
          (o19BeforeAppendedSelected (actorPrefix swap) (actorLeft swap) (actorRight swap :: actorSuffix swap) member))))
  where
    0 originalMember : Elem selected sourceOrder
    originalMember = o19CoreSourceSiteMember swap (safetyLeftInOrder safety) (safetyRightInOrder safety) (O19SiteBefore member)
o19MeasureCoreAtSite {selected} nameEq keyEq protocol swap source blocks bundle safety unique whole allCore pair (O19SiteAfter member) =
  o19ReachUntouchedCoreInFrame nameEq keyEq protocol source (cursorTrace (columnCursor (expandedRun whole)))
    (cursorDerivation (columnCursor (expandedRun whole))) bundle (cursorBundle (columnCursor (expandedRun whole))) unique
    (decomposedBlock blocks selected originalMember) (allCore selected originalMember)
    (o19ExpandedUntouchedAfterFrame (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))
      (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)) (safetyBlocksOrdered safety) (safetyBlocksAdjacent safety)
      (expandedRun whole) (decomposedBlock blocks selected originalMember)
      (decomposedBlocksFollowOrder blocks (actorRight swap) selected (safetyRightInOrder safety) originalMember
        (replace {p = BeforeIn (actorRight swap) selected} (sym (actorBeforeExact swap))
          (o19BeforeInPrepend (actorPrefix swap) (BeforeThere {other = actorLeft swap} (BeforeHere member))))))
  where
    0 originalMember : Elem selected sourceOrder
    originalMember = o19CoreSourceSiteMember swap (safetyLeftInOrder safety) (safetyRightInOrder safety) (O19SiteAfter member)

||| Numeric order of all sixteen actual site pairs.  Equal/reversed
||| selected positions are impossible by original/target order uniqueness.
||| No additional target ordinal or reached BlockBefore is assumed.
export
0 o19CoreSiteBoundary :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, sourceLast : SystemState name key value world error} -> (source : Transitions first sourceLast) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  {early, late : name} ->
  (earlySite : O19SwapSite (actorPrefix swap) (actorLeft swap) (actorRight swap) (actorSuffix swap) early) ->
  (lateSite : O19SwapSite (actorPrefix swap) (actorLeft swap) (actorRight swap) (actorSuffix swap) late) ->
  BeforeIn early late targetOrder ->
  LTE (o19CoreTargetSiteStart swap blocks (safetyLeftInOrder safety) (safetyRightInOrder safety) earlySite +
    actorBlockTransitionCount (decomposedBlock blocks early (o19CoreSourceSiteMember swap (safetyLeftInOrder safety) (safetyRightInOrder safety) earlySite)))
    (o19CoreTargetSiteStart swap blocks (safetyLeftInOrder safety) (safetyRightInOrder safety) lateSite)
o19CoreSiteBoundary nameEq keyEq protocol swap source blocks bundle safety earlySite lateSite ordered =
  solve earlySite lateSite (replace {p = BeforeIn early late} (actorAfterExact swap) ordered)
  where
    0 Site : name -> Type
    Site = O19SwapSite (actorPrefix swap) (actorLeft swap) (actorRight swap) (actorSuffix swap)
    0 sourceMember : {selected : name} -> Site selected -> Elem selected sourceOrder
    sourceMember = o19CoreSourceSiteMember swap (safetyLeftInOrder safety) (safetyRightInOrder safety)
    0 original : {selected : name} -> Site selected -> LocatedOpenEpisodeBlock name key world error value nameEq keyEq selected source
    original {selected} site = decomposedBlock blocks selected (sourceMember site)
    0 targetStart : {selected : name} -> Site selected -> Nat
    targetStart = o19CoreTargetSiteStart swap blocks (safetyLeftInOrder safety) (safetyRightInOrder safety)
    0 newOrder : List name
    newOrder = actorPrefix swap ++ (actorRight swap :: actorLeft swap :: actorSuffix swap)
    0 newUnique : UniqueKeys newOrder
    newUnique = o19SwapLeadingUnique (actorPrefix swap) (actorLeft swap) (actorRight swap) (actorSuffix swap)
      (replace {p = UniqueKeys} (actorBeforeExact swap) (o19DecomposedOrderUnique sourceOrder blocks))
    0 sourceBound : {x, y : name} -> (a : Site x) -> (b : Site y) ->
      BeforeIn x y (actorPrefix swap ++ (actorLeft swap :: actorRight swap :: actorSuffix swap)) ->
      LTE (transitionCount (traceBeforeBlock (original a)) + actorBlockTransitionCount (original a))
        (transitionCount (traceBeforeBlock (original b)))
    sourceBound {x} {y} a b order =
      replace {p = \end => LTE end (transitionCount (traceBeforeBlock (original b)))} (o19PrefixThroughCount (original a))
        (o19OrderedBoundaryLTE source (original a) (original b) (decomposedBlocksFollowOrder blocks x y (sourceMember a) (sourceMember b)
          (replace {p = BeforeIn x y} (sym (actorBeforeExact swap)) order)))
    0 endLeft : (targetStart O19SiteLeft + actorBlockTransitionCount (original O19SiteLeft)) =
      transitionCount (traceBeforeBlock (original O19SiteRight)) + actorBlockTransitionCount (original O19SiteRight)
    endLeft = trans (sym (plusAssociative (targetStart O19SiteRight) (actorBlockTransitionCount (original O19SiteRight))
      (actorBlockTransitionCount (original O19SiteLeft))))
      (trans (cong (targetStart O19SiteRight +) (plusCommutative (actorBlockTransitionCount (original O19SiteRight))
        (actorBlockTransitionCount (original O19SiteLeft))))
        (trans (plusAssociative (targetStart O19SiteRight) (actorBlockTransitionCount (original O19SiteLeft)) (actorBlockTransitionCount (original O19SiteRight)))
          (cong (+ actorBlockTransitionCount (original O19SiteRight))
            (sym (o19AdjacentBlockStartCount (original O19SiteLeft) (original O19SiteRight) (safetyBlocksOrdered safety) (safetyBlocksAdjacent safety))))))
    0 solve : {x, y : name} -> (a : Site x) -> (b : Site y) -> BeforeIn x y newOrder ->
      LTE (targetStart a + actorBlockTransitionCount (original a)) (targetStart b)
    solve a@(O19SiteBefore p) b@(O19SiteBefore q) order = sourceBound a b
      (o19BeforeChangeSuffix (actorPrefix swap) (actorRight swap :: actorLeft swap :: actorSuffix swap)
        (actorLeft swap :: actorRight swap :: actorSuffix swap) newUnique q order)
    solve a@(O19SiteBefore p) O19SiteRight order = sourceBound a O19SiteLeft
      (o19BeforeAppendedSelected (actorPrefix swap) (actorLeft swap) (actorRight swap :: actorSuffix swap) p)
    solve a@(O19SiteBefore p) O19SiteLeft order = transitive
      (sourceBound a O19SiteLeft (o19BeforeAppendedSelected (actorPrefix swap) (actorLeft swap) (actorRight swap :: actorSuffix swap) p))
      (lteAddRight (targetStart O19SiteRight))
    solve a@(O19SiteBefore p) b@(O19SiteAfter q) order = sourceBound a b
      (o19BeforeAcrossAppend (actorPrefix swap) (actorLeft swap :: actorRight swap :: actorSuffix swap) p (There (There q)))
    solve O19SiteRight (O19SiteBefore q) order = void (o19BeforeAsymmetric newUnique order
      (o19BeforeAppendedSelected (actorPrefix swap) (actorRight swap) (actorLeft swap :: actorSuffix swap) q))
    solve O19SiteRight O19SiteRight order = void (o19BeforeAsymmetric newUnique order order)
    solve O19SiteRight O19SiteLeft order = reflexive
    solve O19SiteRight b@(O19SiteAfter q) order = transitive (lteAddRight (targetStart O19SiteLeft))
      (replace {p = \end => LTE end (targetStart b)} (sym endLeft)
        (sourceBound O19SiteRight b (o19BeforeInPrepend (actorPrefix swap) (BeforeThere {other = actorLeft swap} (BeforeHere q)))))
    solve O19SiteLeft (O19SiteBefore q) order = void (o19BeforeAsymmetric newUnique order
      (o19BeforeAcrossAppend (actorPrefix swap) (actorRight swap :: actorLeft swap :: actorSuffix swap) q (There Here)))
    solve O19SiteLeft O19SiteRight order = void (o19BeforeAsymmetric newUnique order
      (o19BeforeInPrepend (actorPrefix swap) (BeforeHere Here)))
    solve O19SiteLeft O19SiteLeft order = void (o19BeforeAsymmetric newUnique order order)
    solve O19SiteLeft b@(O19SiteAfter q) order = replace {p = \end => LTE end (targetStart b)} (sym endLeft)
      (sourceBound O19SiteRight b (o19BeforeInPrepend (actorPrefix swap) (BeforeThere {other = actorLeft swap} (BeforeHere q))))
    solve (O19SiteAfter p) (O19SiteBefore q) order = void (o19BeforeAsymmetric newUnique order
      (o19BeforeAcrossAppend (actorPrefix swap) (actorRight swap :: actorLeft swap :: actorSuffix swap) q (There (There p))))
    solve (O19SiteAfter p) O19SiteRight order = void (o19BeforeAsymmetric newUnique order
      (o19BeforeInPrepend (actorPrefix swap) (BeforeHere (There p))))
    solve (O19SiteAfter p) O19SiteLeft order = void (o19BeforeAsymmetric newUnique order
      (o19BeforeInPrepend (actorPrefix swap) (BeforeThere {other = actorRight swap} (BeforeHere p))))
    solve {x} {y} a@(O19SiteAfter p) b@(O19SiteAfter q) order = sourceBound a b
      (replace {p = BeforeIn x y} (sym (appendAssociative (actorPrefix swap) [actorLeft swap, actorRight swap] (actorSuffix swap)))
        (o19BeforeChangePrefix (actorPrefix swap ++ [actorRight swap, actorLeft swap])
          (actorPrefix swap ++ [actorLeft swap, actorRight swap]) (actorSuffix swap)
          (replace {p = UniqueKeys} (appendAssociative (actorPrefix swap) [actorRight swap, actorLeft swap] (actorSuffix swap)) newUnique)
          p (replace {p = BeforeIn x y} (appendAssociative (actorPrefix swap) [actorRight swap, actorLeft swap] (actorSuffix swap)) order)))

||| Reached package for arbitrary target order in the core-only subdomain.
||| Every selector is extracted from actual membership and every mixed-order
||| gap is reconstructed on the exact trace of the produced Whole.
export
0 o19ReachedFromAllExpandedCores :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, sourceLast : SystemState name key value world error} -> (source : Transitions first sourceLast) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (whole : O19WholeBlockUnconditionalObligation name key world error value nameEq keyEq protocol swap source blocks bundle safety unique) ->
  ((actor : name) -> (member : Elem actor sourceOrder) -> ActorLifecycleCore nameEq actor (blockBody (decomposedBlock blocks actor member))) ->
  O19ReachedUnconditionalObligation name key world error value nameEq keyEq protocol swap source blocks bundle safety unique whole
o19ReachedFromAllExpandedCores nameEq keyEq protocol swap source blocks bundle safety unique whole allCore =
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
    choose member = o19MeasureCoreAtSite nameEq keyEq protocol swap source blocks bundle safety unique whole allCore
      (o19ReachedSelectedMeasured nameEq keyEq protocol source
        (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))
        (safetyBlocksOrdered safety) bundle unique (allCore (actorLeft swap) (safetyLeftInOrder safety))
        (allCore (actorRight swap) (safetyRightInOrder safety)) (expandedRun whole)) (site member)
    0 physicalOrder : {early, late : name} -> {earlyStart, earlyWidth, lateStart, lateWidth : Nat} ->
      (a : O19MeasuredBlock name key world error value nameEq keyEq early (cursorTrace (columnCursor (expandedRun whole))) earlyStart earlyWidth) ->
      (b : O19MeasuredBlock name key world error value nameEq keyEq late (cursorTrace (columnCursor (expandedRun whole))) lateStart lateWidth) ->
      LTE (earlyStart + earlyWidth) lateStart ->
      BlockBefore name key world error value nameEq keyEq (cursorTrace (columnCursor (expandedRun whole))) early late (measuredBlock a) (measuredBlock b)
    physicalOrder a b bound = o19BlockBeforeByCount (cursorTrace (columnCursor (expandedRun whole))) (measuredBlock a) (measuredBlock b)
      (replace {p = \ends => LTE (fst ends) (snd ends)}
        (sym (cong2 MkPair (trans (o19PrefixThroughCount (measuredBlock a)) (cong2 (+) (measuredStart a) (measuredWidth a))) (measuredStart b))) bound)

||| Actual production-shaped operational block swap for an arbitrarily
||| long core-only actor order, using R210's local selected crossing labels.
||| No extra actor is removed from the order or given a reached-block oracle.
export
0 o19OperationalAllExpandedCores :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, sourceLast : SystemState name key value world error} -> (source : Transitions first sourceLast) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  ((actor : name) -> (member : Elem actor sourceOrder) -> ActorLifecycleCore nameEq actor (blockBody (decomposedBlock blocks actor member))) ->
  O19LocalLabels (O19OwnedPaperLabel (actorLeft swap)) (actorBlockTrace (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))) ->
  O19LocalLabels (O19ExpandedRightLabel (actorLeft swap) (actorRight swap)) (actorBlockTrace (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) ->
  (O19AtMostOneExternalBlock nameEq (actorBlockTrace (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)))
      (actorBlockTrace (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))),
   OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks bundle safety)
o19OperationalAllExpandedCores nameEq keyEq protocol swap source blocks bundle safety unique allCore leftLabels rightLabels =
  (o19SanctionedCoreLeftOneExternal nameEq swap safety (allCore (actorLeft swap) (safetyLeftInOrder safety)),
   assemble (o19WholeFromExpandedSelectedColumns nameEq keyEq protocol swap source blocks bundle safety unique
     (o19ExpandedSelectedColumns nameEq keyEq protocol swap source blocks bundle safety unique leftLabels rightLabels)))
  where
    0 assemble : (whole : O19WholeBlockUnconditionalObligation name key world error value nameEq keyEq protocol swap source blocks bundle safety unique) ->
      OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks bundle safety
    assemble whole = o19ExpandedOperationalFromPackages nameEq keyEq protocol swap source blocks bundle safety unique whole
      (o19ReachedFromAllExpandedCores nameEq keyEq protocol swap source blocks bundle safety unique whole allCore)

||| Eliminate the four positional cases at the defining reduction boundary.
||| Collateral producers and selected measured values share the actual target;
||| no case claims its native cursor or needs its own ordering premise here.
export
0 o19ChooseMeasuredSite :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {sourceOrder, targetOrder : List name} ->
  (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, sourceLast, targetLast : SystemState name key value world error} ->
  {source : Transitions first sourceLast} -> {target : Transitions first targetLast} ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (leftIn : Elem (actorLeft swap) sourceOrder) -> (rightIn : Elem (actorRight swap) sourceOrder) ->
  (O19MeasuredBlock name key world error value nameEq keyEq (actorRight swap) target
    (transitionCount (traceBeforeBlock (decomposedBlock blocks (actorLeft swap) leftIn)))
    (actorBlockTransitionCount (decomposedBlock blocks (actorRight swap) rightIn)),
   O19MeasuredBlock name key world error value nameEq keyEq (actorLeft swap) target
    (transitionCount (traceBeforeBlock (decomposedBlock blocks (actorLeft swap) leftIn)) +
      actorBlockTransitionCount (decomposedBlock blocks (actorRight swap) rightIn))
    (actorBlockTransitionCount (decomposedBlock blocks (actorLeft swap) leftIn))) ->
  ({selected : name} -> (member : Elem selected (actorPrefix swap)) ->
    O19MeasuredBlock name key world error value nameEq keyEq selected target
      (transitionCount (traceBeforeBlock (decomposedBlock blocks selected (o19CoreSourceSiteMember swap leftIn rightIn (O19SiteBefore member)))))
      (actorBlockTransitionCount (decomposedBlock blocks selected (o19CoreSourceSiteMember swap leftIn rightIn (O19SiteBefore member))))) ->
  ({selected : name} -> (member : Elem selected (actorSuffix swap)) ->
    O19MeasuredBlock name key world error value nameEq keyEq selected target
      (transitionCount (traceBeforeBlock (decomposedBlock blocks selected (o19CoreSourceSiteMember swap leftIn rightIn (O19SiteAfter member)))))
      (actorBlockTransitionCount (decomposedBlock blocks selected (o19CoreSourceSiteMember swap leftIn rightIn (O19SiteAfter member))))) ->
  {selected : name} -> (site : O19SwapSite (actorPrefix swap) (actorLeft swap) (actorRight swap) (actorSuffix swap) selected) ->
  O19MeasuredBlock name key world error value nameEq keyEq selected target (o19CoreTargetSiteStart swap blocks leftIn rightIn site)
    (actorBlockTransitionCount (decomposedBlock blocks selected (o19CoreSourceSiteMember swap leftIn rightIn site)))
o19ChooseMeasuredSite swap blocks leftIn rightIn pair before after O19SiteRight = fst pair
o19ChooseMeasuredSite swap blocks leftIn rightIn pair before after O19SiteLeft = snd pair
o19ChooseMeasuredSite swap blocks leftIn rightIn pair before after (O19SiteBefore member) = before member
o19ChooseMeasuredSite swap blocks leftIn rightIn pair before after (O19SiteAfter member) = after member
