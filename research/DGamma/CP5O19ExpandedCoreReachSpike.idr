module DGamma.CP5O19ExpandedCoreReachSpike

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRankObservationSpike
import DGamma.CP5ImmutableBirthMetadataSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19GridCertificationSpike
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O19ExpandedWholeSpike
import DGamma.CP5O19ExpandedCartesianSpike
import DGamma.CP5O19SanctionedOpeningGuardSpike
import DGamma.CP5O19WholeBlockSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianColumnsSpike
import DGamma.CP5O19ReachedBlocksSpike
import DGamma.CP5O19ReachedDecompositionSpike
import DGamma.CP5O19PaperBranchCompletenessSpike
import DGamma.CP5O19SameChainAssemblySpike
import DGamma.CP5O19OperationalAssemblySpike
import DGamma.CP5O19ExpandedAssemblySpike
import DGamma.CP5O19RootInputSeparationSpike
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Immutable child/root parent and component across actual source/reached
||| cuts: recover each real native birth by the empty-origin theorem, and
||| compare the reached birth's replay origin by original birth uniqueness.
export
0 o19ReplayCutMetadata :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {first, sourceLast, targetLast, a, b : SystemState name key value world error} ->
  (source : Transitions first sourceLast) -> (target : Transitions first targetLast) ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  (sourcePrefix : Transitions first a) -> (sourceTail : Transitions a sourceLast) ->
  appendTransitions sourcePrefix sourceTail = source ->
  (targetPrefix : Transitions first b) -> (targetTail : Transitions b targetLast) ->
  appendTransitions targetPrefix targetTail = target ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq target ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  (actor : name) -> (old, reached : Fiber name key value world error) ->
  lookupFiber @{nameEq} actor (registry a) = Just old -> lookupFiber @{nameEq} actor (registry b) = Just reached ->
  (fiberParent old, fiberComponent old) = (fiberParent reached, fiberComponent reached)
o19ReplayCutMetadata {name} {key} {world} {error} {value} nameEq keyEq protocol source target chain
  sourcePrefix sourceTail sourceExact targetPrefix targetTail targetExact sourceBundle targetBundle unique actor old reached sourceFound targetFound =
  uniqueRawBirthMetadata name key world error value nameEq keyEq source unique actor
    (fiberParent old) (fiberParent reached) (fiberComponent old) (fiberComponent reached)
    (rawMetadataBirthAtPrefix name key world error value nameEq keyEq source sourcePrefix sourceTail sourceExact
      (fst (alignedAppendSplit sourcePrefix sourceTail (replace {p = AlignedTransitions name key world error value nameEq keyEq}
        (sym sourceExact) (replayAligned sourceBundle)))) (replayInitialEmpty sourceBundle) actor old sourceFound)
    (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain)
      (rawMetadataBirthAtPrefix name key world error value nameEq keyEq target targetPrefix targetTail targetExact
        (fst (alignedAppendSplit targetPrefix targetTail (replace {p = AlignedTransitions name key world error value nameEq keyEq}
          (sym targetExact) (replayAligned targetBundle)))) (replayInitialEmpty targetBundle) actor reached targetFound))

||| Exact core grammar under native replay. Same word orders the two core
||| spines; source parent and component information is NOT copied blindly.
||| Every reached controlled fiber is recovered from its own checked edge.
export
0 o19ReplayCoreGrammar :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {first, sourceLast, targetLast : SystemState name key value world error} ->
  (source : Transitions first sourceLast) -> (target : Transitions first targetLast) ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq target ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  (owner : name) ->
  {a, b, c, d : SystemState name key value world error} ->
  (sourcePrefix : Transitions first a) -> (sourceCore : Transitions a b) -> (sourceSuffix : Transitions b sourceLast) ->
  (targetPrefix : Transitions first c) -> (targetCore : Transitions c d) -> (targetSuffix : Transitions d targetLast) ->
  appendTransitions sourcePrefix (appendTransitions sourceCore sourceSuffix) = source ->
  appendTransitions targetPrefix (appendTransitions targetCore targetSuffix) = target ->
  o19ActionWord targetCore = o19ActionWord sourceCore ->
  ActorLifecycleCore nameEq owner sourceCore -> ActorLifecycleCore nameEq owner targetCore
o19ReplayCoreGrammar nameEq keyEq protocol source target chain sourceBundle targetBundle unique owner
  sourcePrefix _ sourceSuffix targetPrefix NoTransitions targetSuffix sourceExact targetExact words grammar = CoreLifecycleEnd
o19ReplayCoreGrammar nameEq keyEq protocol source target chain sourceBundle targetBundle unique owner
  sourcePrefix _ sourceSuffix targetPrefix (MoreTransitions reached targetRest) targetSuffix sourceExact targetExact words CoreLifecycleEnd =
  void (uninhabited (cong length words))
o19ReplayCoreGrammar {name} {key} {world} {error} {value} nameEq keyEq protocol source target chain sourceBundle targetBundle unique owner
  sourcePrefix _ sourceSuffix targetPrefix (MoreTransitions reached targetRest) targetSuffix sourceExact targetExact words
  (CoreLifecycleStep step rest life owned tail) =
    CoreLifecycleStep reached targetRest (trans (cong isLifecycleAction (fst (consInjective words))) life)
      (trans (o19TransitionActorOwner reached) (trans (cong actionOwner (fst (consInjective words)))
        (trans (sym (o19TransitionActorOwner step)) owned)))
      (o19ReplayCoreGrammar nameEq keyEq protocol source target chain sourceBundle targetBundle unique owner
        (appendTransitions sourcePrefix (MoreTransitions step NoTransitions)) rest sourceSuffix
        (appendTransitions targetPrefix (MoreTransitions reached NoTransitions)) targetRest targetSuffix
        (trans (appendTransitionsAssociative sourcePrefix (MoreTransitions step NoTransitions) (appendTransitions rest sourceSuffix)) sourceExact)
        (trans (appendTransitionsAssociative targetPrefix (MoreTransitions reached NoTransitions) (appendTransitions targetRest targetSuffix)) targetExact)
        (snd (consInjective words)) tail)
o19ReplayCoreGrammar {name} {key} {world} {error} {value} nameEq keyEq protocol source target chain sourceBundle targetBundle unique owner
  sourcePrefix _ sourceSuffix targetPrefix (MoreTransitions reached targetRest) targetSuffix sourceExact targetExact words
  (CoreYieldedRegistrationStep step rest yielded tail) =
    CoreYieldedRegistrationStep reached targetRest (trans (fst (consInjective words)) yielded)
      (o19ReplayCoreGrammar nameEq keyEq protocol source target chain sourceBundle targetBundle unique owner
        (appendTransitions sourcePrefix (MoreTransitions step NoTransitions)) rest sourceSuffix
        (appendTransitions targetPrefix (MoreTransitions reached NoTransitions)) targetRest targetSuffix
        (trans (appendTransitionsAssociative sourcePrefix (MoreTransitions step NoTransitions) (appendTransitions rest sourceSuffix)) sourceExact)
        (trans (appendTransitionsAssociative targetPrefix (MoreTransitions reached NoTransitions) (appendTransitions targetRest targetSuffix)) targetExact)
        (snd (consInjective words)) tail)
o19ReplayCoreGrammar {name} {key} {world} {error} {value} nameEq keyEq protocol source target chain sourceBundle targetBundle unique owner
  sourcePrefix _ sourceSuffix targetPrefix (MoreTransitions reached targetRest) targetSuffix sourceExact targetExact words
  (CoreChildRetireStep step rest child fiber found parent labelled tail) =
    case o19AlignedControlSourceFiber nameEq keyEq child reached
      (fst (alignedAppendSplit (MoreTransitions reached NoTransitions) (appendTransitions targetRest targetSuffix)
        (snd (alignedAppendSplit targetPrefix (MoreTransitions reached (appendTransitions targetRest targetSuffix))
          (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym targetExact) (replayAligned targetBundle))))))
      LocalRetire (trans (fst (consInjective words)) labelled) of
        (targetFiber ** targetFound) =>
          CoreChildRetireStep reached targetRest child targetFiber targetFound
            (trans (sym (cong fst (o19ReplayCutMetadata nameEq keyEq protocol source target chain
              sourcePrefix (MoreTransitions step (appendTransitions rest sourceSuffix)) sourceExact
              targetPrefix (MoreTransitions reached (appendTransitions targetRest targetSuffix)) targetExact
              sourceBundle targetBundle unique child fiber targetFiber found targetFound))) parent)
            (trans (fst (consInjective words)) labelled)
            (o19ReplayCoreGrammar nameEq keyEq protocol source target chain sourceBundle targetBundle unique owner
                (appendTransitions sourcePrefix (MoreTransitions step NoTransitions)) rest sourceSuffix
                (appendTransitions targetPrefix (MoreTransitions reached NoTransitions)) targetRest targetSuffix
                (trans (appendTransitionsAssociative sourcePrefix (MoreTransitions step NoTransitions) (appendTransitions rest sourceSuffix)) sourceExact)
                (trans (appendTransitionsAssociative targetPrefix (MoreTransitions reached NoTransitions) (appendTransitions targetRest targetSuffix)) targetExact)
                (snd (consInjective words)) tail)
o19ReplayCoreGrammar {name} {key} {world} {error} {value} nameEq keyEq protocol source target chain sourceBundle targetBundle unique owner
  sourcePrefix _ sourceSuffix targetPrefix (MoreTransitions reached targetRest) targetSuffix sourceExact targetExact words
  (CoreChildRemoveStep step rest child fiber found parent labelled tail) =
    case o19AlignedControlSourceFiber nameEq keyEq child reached
      (fst (alignedAppendSplit (MoreTransitions reached NoTransitions) (appendTransitions targetRest targetSuffix)
        (snd (alignedAppendSplit targetPrefix (MoreTransitions reached (appendTransitions targetRest targetSuffix))
          (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym targetExact) (replayAligned targetBundle))))))
      LocalRemove (trans (fst (consInjective words)) labelled) of
        (targetFiber ** targetFound) =>
          CoreChildRemoveStep reached targetRest child targetFiber targetFound
            (trans (sym (cong fst (o19ReplayCutMetadata nameEq keyEq protocol source target chain
              sourcePrefix (MoreTransitions step (appendTransitions rest sourceSuffix)) sourceExact
              targetPrefix (MoreTransitions reached (appendTransitions targetRest targetSuffix)) targetExact
              sourceBundle targetBundle unique child fiber targetFiber found targetFound))) parent)
            (trans (fst (consInjective words)) labelled)
            (o19ReplayCoreGrammar nameEq keyEq protocol source target chain sourceBundle targetBundle unique owner
                (appendTransitions sourcePrefix (MoreTransitions step NoTransitions)) rest sourceSuffix
                (appendTransitions targetPrefix (MoreTransitions reached NoTransitions)) targetRest targetSuffix
                (trans (appendTransitionsAssociative sourcePrefix (MoreTransitions step NoTransitions) (appendTransitions rest sourceSuffix)) sourceExact)
                (trans (appendTransitionsAssociative targetPrefix (MoreTransitions reached NoTransitions) (appendTransitions targetRest targetSuffix)) targetExact)
                (snd (consInjective words)) tail)

||| Produce a reached located core from the actual aligned range, original
||| core grammar and real outside-lifecycle facts. Both Begin and every body
||| point are refreshed on the same resulting native trace.
export
0 o19LocatedReachedCore :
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
  LocatedOpenEpisodeBlock name key world error value nameEq keyEq selected target
o19LocatedReachedCore {before} {rangeEnd} {sourceLast} {targetLast} nameEq keyEq protocol selected source target chain
  sourceBundle targetBundle unique block core earlier middle later exact range noEarlier noLater =
  MkLocatedOpenEpisodeBlock before (rangeStart range) rangeEnd earlier (rangeOpening range) (rangeBody range)
    (o19BeginRangeInstalled nameEq keyEq selected middle (o19ActionWord (blockBody block)) range
      (fst (o19NoUnloadAppendSplit selected middle later
        (snd (o19NoUnloadAppendSplit selected earlier (appendTransitions middle later)
          (replace {p = NoParentUnload selected} (sym exact)
            (o19NoUnloadFromOrigins selected source target (\occurrence => replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) occurrence)
              (o19OriginalBlockNoUnload nameEq keyEq selected source block))))))))
    (ActorWithoutForcedRoots (rangeBody range) (o19ReplayCoreGrammar nameEq keyEq protocol source target chain sourceBundle targetBundle unique selected
      (prefixToBlockOpening block) (blockBody block) (traceAfterBlock block)
      (appendTransitions earlier (MoreTransitions (beginTransition (rangeOpening range)) NoTransitions)) (rangeBody range) later
      (trans (appendTransitionsAssociative (traceBeforeBlock block) (MoreTransitions (beginTransition (blockOpening block)) NoTransitions)
        (appendTransitions (blockBody block) (traceAfterBlock block))) (blockDecomposition block))
      (trans (appendTransitionsAssociative earlier (MoreTransitions (beginTransition (rangeOpening range)) NoTransitions)
        (appendTransitions (rangeBody range) later)) reachedExact)
      (rangeBodyWord range) core)) later noEarlier noLater
    (trans (sym (o19SupportedActiveObserved nameEq selected sourceLast targetLast
      (lookupFiber @{nameEq} selected (registry sourceLast)) (lookupFiber @{nameEq} selected (registry targetLast)) Refl Refl
      (controlPointwise (replayedControls (o19FiniteEndpoint nameEq keyEq chain (replayFinalWellFormed sourceBundle))) selected)))
      (blockActiveAtFinal block)) reachedExact
  where
    0 reachedExact : appendTransitions earlier (MoreTransitions (beginTransition (rangeOpening range))
      (appendTransitions (rangeBody range) later)) = target
    reachedExact = trans (cong (\segment => appendTransitions earlier (appendTransitions segment later)) (rangeDecomposition range)) exact

||| Derive outside-lifecycle of both reached blocks from actual ordered
||| original words and the actual output cuts. This also covers controls,
||| without pretending a new Retire/Remove is a legacy lifecycle node.
export
0 o19ExpandedOutsideLifecycle :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {left, right : name} ->
  (leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq left source) ->
  (rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq right source) ->
  (ordered : BlockBefore name key world error value nameEq keyEq source left right leftBlock rightBlock) ->
  (run : O19ColumnRun name key world error value protocol nameEq keyEq source (traceBeforeBlock leftBlock)
    (o19ActionWord (actorBlockTrace leftBlock)) (o19ActionWord (actorBlockTrace rightBlock)) (o19ActionWord (traceAfterBlock rightBlock))) ->
  (cut : O19WordCut name key world error value (o19ActionWord (actorBlockTrace leftBlock)) (o19ActionWord (traceAfterBlock rightBlock)) (columnRest run)) ->
  ((NoLifecycleBy right (traceBeforeBlock leftBlock), NoLifecycleBy right (columnRest run)),
   (NoLifecycleBy left (appendTransitions (traceBeforeBlock leftBlock) (columnRight run)), NoLifecycleBy left (cutSuffix cut)))
o19ExpandedOutsideLifecycle leftBlock rightBlock ordered run cut =
  ((fst outer,
    o19NoLifecycleFromWord right (columnRest run) (\action, member =>
      o19ElemAppendCases (o19ActionWord (actorBlockTrace leftBlock)) (o19ActionWord (traceAfterBlock rightBlock))
        (\inLeft => o19NoLifecycleWordMember right (traceBeforeBlock rightBlock) (noEarlierLifecycle rightBlock) action
          (replace {p = Elem action} (sym sourceRightBefore)
            (snd (o19ElemAppendInjections (o19ActionWord (traceBeforeBlock leftBlock))
              (o19ActionWord (actorBlockTrace leftBlock) ++ o19ActionWord (betweenBlocks ordered)))
              (fst (o19ElemAppendInjections (o19ActionWord (actorBlockTrace leftBlock)) (o19ActionWord (betweenBlocks ordered))) inLeft))))
        (o19NoLifecycleWordMember right (traceAfterBlock rightBlock) (noLaterLifecycle rightBlock) action)
        (replace {p = Elem action} (columnRestWord run) member))),
   (o19NoLifecycleFromWord left (appendTransitions (traceBeforeBlock leftBlock) (columnRight run)) (\action, member =>
      o19ElemAppendCases (o19ActionWord (traceBeforeBlock leftBlock)) (o19ActionWord (columnRight run))
        (o19NoLifecycleWordMember left (traceBeforeBlock leftBlock) (noEarlierLifecycle leftBlock) action)
        (\inRight => o19NoLifecycleWordMember left (traceAfterBlock leftBlock) (noLaterLifecycle leftBlock) action
          (replace {p = Elem action} (sym (o19OrderedAfterWord leftBlock rightBlock ordered))
            (snd (o19ElemAppendInjections (o19ActionWord (betweenBlocks ordered))
              (o19ActionWord (actorBlockTrace rightBlock) ++ o19ActionWord (traceAfterBlock rightBlock)))
              (fst (o19ElemAppendInjections (o19ActionWord (actorBlockTrace rightBlock)) (o19ActionWord (traceAfterBlock rightBlock)))
                (replace {p = Elem action} (columnRightWord run) inRight)))))
        (replace {p = Elem action} (o19ActionWordAppend (traceBeforeBlock leftBlock) (columnRight run)) member)),
    o19NoLifecycleFromWord left (cutSuffix cut) (\action, member =>
      o19NoLifecycleWordMember left (traceAfterBlock rightBlock) (snd outer) action (replace {p = Elem action} (cutRightWord cut) member))))
  where
    0 outer : (NoLifecycleBy right (traceBeforeBlock leftBlock), NoLifecycleBy left (traceAfterBlock rightBlock))
    outer = o19OrderedOuterNoLifecycle leftBlock rightBlock ordered
    0 sourceRightBefore : o19ActionWord (traceBeforeBlock rightBlock) = o19ActionWord (traceBeforeBlock leftBlock) ++
      (o19ActionWord (actorBlockTrace leftBlock) ++ o19ActionWord (betweenBlocks ordered))
    sourceRightBefore = trans (o19OrderedBeforeWord leftBlock rightBlock ordered)
      (trans (cong (++ o19ActionWord (betweenBlocks ordered))
        (trans (cong o19ActionWord (appendTransitionsAssociative (traceBeforeBlock leftBlock)
          (MoreTransitions (beginTransition (blockOpening leftBlock)) NoTransitions) (blockBody leftBlock)))
          (o19ActionWordAppend (traceBeforeBlock leftBlock) (actorBlockTrace leftBlock))))
        (sym (appendAssociative (o19ActionWord (traceBeforeBlock leftBlock)) (o19ActionWord (actorBlockTrace leftBlock)) (o19ActionWord (betweenBlocks ordered)))))

public export
record O19ReachedCorePair
  (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (keyEq : DecEq key) (left, right : name)
  {first, last : SystemState name key value world error} (trace : Transitions first last) where
  constructor MkO19ReachedCorePair
  reachedRightCore : LocatedOpenEpisodeBlock name key world error value nameEq keyEq right trace
  reachedLeftCore : LocatedOpenEpisodeBlock name key world error value nameEq keyEq left trace
  0 reachedCoreOrder : BlockBefore name key world error value nameEq keyEq trace right left reachedRightCore reachedLeftCore

||| Produce both selected reached core-only episodes, including exact child
||| Retire/Remove lookups and their native adjacent block order. The cut is
||| selected from the OWN column result, never supplied by the caller.
export
0 o19ReachSelectedCorePair :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {first, sourceLast : SystemState name key value world error} -> (source : Transitions first sourceLast) ->
  {left, right : name} ->
  (leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq left source) ->
  (rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq right source) ->
  (ordered : BlockBefore name key world error value nameEq keyEq source left right leftBlock rightBlock) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  ActorLifecycleCore nameEq left (blockBody leftBlock) -> ActorLifecycleCore nameEq right (blockBody rightBlock) ->
  (run : O19ColumnRun name key world error value protocol nameEq keyEq source (traceBeforeBlock leftBlock)
    (o19ActionWord (actorBlockTrace leftBlock)) (o19ActionWord (actorBlockTrace rightBlock)) (o19ActionWord (traceAfterBlock rightBlock))) ->
  O19ReachedCorePair name key world error value nameEq keyEq left right (cursorTrace (columnCursor run))
o19ReachSelectedCorePair {left} {right} nameEq keyEq protocol source leftBlock rightBlock ordered bundle unique leftCore rightCore run =
  consumeCut (o19ColumnLeftCut (traceBeforeBlock leftBlock) (o19ActionWord (actorBlockTrace leftBlock))
    (o19ActionWord (actorBlockTrace rightBlock)) (o19ActionWord (traceAfterBlock rightBlock)) run)
  where
    0 consumeCut : (cut : O19WordCut name key world error value (o19ActionWord (actorBlockTrace leftBlock))
      (o19ActionWord (traceAfterBlock rightBlock)) (columnRest run)) ->
      O19ReachedCorePair name key world error value nameEq keyEq left right (cursorTrace (columnCursor run))
    consumeCut cut = case o19ColumnCutAligned (traceBeforeBlock leftBlock) (o19ActionWord (actorBlockTrace leftBlock))
      (o19ActionWord (actorBlockTrace rightBlock)) (o19ActionWord (traceAfterBlock rightBlock)) run cut of
        (rightAligned, leftAligned, suffixAligned) =>
          ranges (o19BeginRangeObserved nameEq keyEq right (columnRight run) (o19ActionWord (blockBody rightBlock)) rightAligned (columnRightWord run))
            (o19BeginRangeObserved nameEq keyEq left (cutPrefix cut) (o19ActionWord (blockBody leftBlock)) leftAligned (cutLeftWord cut))
      where
        0 ranges : (rightRange : O19BeginRange name key world error value nameEq keyEq right (columnRight run) (o19ActionWord (blockBody rightBlock))) ->
          (leftRange : O19BeginRange name key world error value nameEq keyEq left (cutPrefix cut) (o19ActionWord (blockBody leftBlock))) ->
          O19ReachedCorePair name key world error value nameEq keyEq left right (cursorTrace (columnCursor run))
        ranges rightRange leftRange = MkO19ReachedCorePair movedRightCore movedLeftCore
          (MkBlockBefore NoTransitions
            (cong (\leading => appendTransitions leading (MoreTransitions (beginTransition (rangeOpening leftRange)) NoTransitions))
              (cong (appendTransitions (traceBeforeBlock leftBlock)) (sym (rangeDecomposition rightRange)))))
          where
            0 movedRightCore : LocatedOpenEpisodeBlock name key world error value nameEq keyEq right (cursorTrace (columnCursor run))
            movedRightCore = o19LocatedReachedCore nameEq keyEq protocol right source (cursorTrace (columnCursor run)) (cursorDerivation (columnCursor run))
              bundle (cursorBundle (columnCursor run)) unique rightBlock rightCore
              (traceBeforeBlock leftBlock) (columnRight run) (columnRest run) (columnDecomposition run) rightRange
              (fst (fst (o19ExpandedOutsideLifecycle leftBlock rightBlock ordered run cut)))
              (snd (fst (o19ExpandedOutsideLifecycle leftBlock rightBlock ordered run cut)))
            0 movedLeftCore : LocatedOpenEpisodeBlock name key world error value nameEq keyEq left (cursorTrace (columnCursor run))
            movedLeftCore = o19LocatedReachedCore nameEq keyEq protocol left source (cursorTrace (columnCursor run)) (cursorDerivation (columnCursor run))
              bundle (cursorBundle (columnCursor run)) unique leftBlock leftCore
              (appendTransitions (traceBeforeBlock leftBlock) (columnRight run)) (cutPrefix cut) (cutSuffix cut)
              (trans (appendTransitionsAssociative (traceBeforeBlock leftBlock) (columnRight run) (appendTransitions (cutPrefix cut) (cutSuffix cut)))
                (o19ColumnCutDecomposition (traceBeforeBlock leftBlock) (o19ActionWord (actorBlockTrace leftBlock))
                  (o19ActionWord (actorBlockTrace rightBlock)) (o19ActionWord (traceAfterBlock rightBlock)) run cut)) leftRange
              (fst (snd (o19ExpandedOutsideLifecycle leftBlock rightBlock ordered run cut)))
              (snd (snd (o19ExpandedOutsideLifecycle leftBlock rightBlock ordered run cut)))

||| Two-episode order has no unchecked untouched-block selector. The
||| actual reordered pair supplies ALL of its target blocks and order cases.
export
0 o19ReachedFromTwoCorePair :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, sourceLast : SystemState name key value world error} -> (source : Transitions first sourceLast) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (whole : O19WholeBlockUnconditionalObligation name key world error value nameEq keyEq protocol swap source blocks bundle safety unique) ->
  targetOrder = [actorRight swap, actorLeft swap] ->
  O19ReachedCorePair name key world error value nameEq keyEq (actorLeft swap) (actorRight swap) (cursorTrace (columnCursor (expandedRun whole))) ->
  O19ReachedUnconditionalObligation name key world error value nameEq keyEq protocol swap source blocks bundle safety unique whole
o19ReachedFromTwoCorePair nameEq keyEq protocol swap source blocks bundle safety unique whole orderExact pair =
  MkO19ReachedUnconditionalObligation
    (\actor, member => pick actor (replace {p = Elem actor} orderExact member))
    (\early, late, earlyIn, lateIn, order => pairOrder early late
      (replace {p = Elem early} orderExact earlyIn) (replace {p = Elem late} orderExact lateIn)
      (replace {p = BeforeIn early late} orderExact order))
  where
    0 pick : (actor : name) -> Elem actor [actorRight swap, actorLeft swap] ->
      LocatedOpenEpisodeBlock name key world error value nameEq keyEq actor (cursorTrace (columnCursor (expandedRun whole)))
    pick _ member = case member of
      Here => reachedRightCore pair
      There later => case later of
        Here => reachedLeftCore pair
        There absent => void (uninhabited absent)
    0 compareMembers : (early, late : name) -> (earlyIn : Elem early [actorRight swap, actorLeft swap]) ->
      (lateIn : Elem late [actorRight swap, actorLeft swap]) -> early = actorRight swap -> late = actorLeft swap ->
      BlockBefore name key world error value nameEq keyEq (cursorTrace (columnCursor (expandedRun whole))) early late (pick early earlyIn) (pick late lateIn)
    compareMembers _ _ earlyIn lateIn rightExact leftExact = case earlyIn of
      Here => case lateIn of
        Here => void (actorDistinct swap (sym leftExact))
        There later => case later of
          Here => reachedCoreOrder pair
          There absent => void (uninhabited absent)
      There later => case later of
        Here => void (actorDistinct swap rightExact)
        There absent => void (uninhabited absent)
    0 pairOrder : (early, late : name) -> (earlyIn : Elem early [actorRight swap, actorLeft swap]) ->
      (lateIn : Elem late [actorRight swap, actorLeft swap]) -> BeforeIn early late [actorRight swap, actorLeft swap] ->
      BlockBefore name key world error value nameEq keyEq (cursorTrace (columnCursor (expandedRun whole))) early late (pick early earlyIn) (pick late lateIn)
    pairOrder _ late earlyIn lateIn (BeforeHere following) = case following of
      Here => compareMembers (actorRight swap) _ earlyIn lateIn Refl Refl
      There absent => void (uninhabited absent)
    pairOrder early late earlyIn lateIn (BeforeThere following) = case following of
      BeforeHere absent => void (uninhabited absent)
      BeforeThere absent => case absent of BeforeHere m impossible; BeforeThere m impossible

||| Actual R208b same-run operational assembly on the restricted two-actor
||| core-only domain. Neither Whole nor Reached is a premise. The named
||| one-external-block restriction is derived, not silently strengthened to
||| an all-attached or two-external-block crossing theorem.
export
0 o19OperationalTwoExpandedCores :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, sourceLast : SystemState name key value world error} -> (source : Transitions first sourceLast) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  targetOrder = [actorRight swap, actorLeft swap] ->
  ActorLifecycleCore nameEq (actorLeft swap) (blockBody (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))) ->
  ActorLifecycleCore nameEq (actorRight swap) (blockBody (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) ->
  O19LocalLabels (O19OwnedPaperLabel (actorLeft swap)) (actorBlockTrace (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))) ->
  O19LocalLabels (O19ExpandedRightLabel (actorLeft swap) (actorRight swap)) (actorBlockTrace (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) ->
  (O19AtMostOneExternalBlock nameEq (actorBlockTrace (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)))
      (actorBlockTrace (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))),
   OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks bundle safety)
o19OperationalTwoExpandedCores nameEq keyEq protocol swap source blocks bundle safety unique twoActors leftCore rightCore leftLabels rightLabels =
  (o19SanctionedCoreLeftOneExternal nameEq swap safety leftCore,
   assemble (o19WholeFromExpandedSelectedColumns nameEq keyEq protocol swap source blocks bundle safety unique
     (o19ExpandedSelectedColumns nameEq keyEq protocol swap source blocks bundle safety unique leftLabels rightLabels)))
  where
    0 assemble : (whole : O19WholeBlockUnconditionalObligation name key world error value nameEq keyEq protocol swap source blocks bundle safety unique) ->
      OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks bundle safety
    assemble whole = o19ExpandedOperationalFromPackages nameEq keyEq protocol swap source blocks bundle safety unique whole
      (o19ReachedFromTwoCorePair nameEq keyEq protocol swap source blocks bundle safety unique whole twoActors
        (o19ReachSelectedCorePair nameEq keyEq protocol source
          (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))
          (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))
          (safetyBlocksOrdered safety) bundle unique leftCore rightCore (expandedRun whole)))
