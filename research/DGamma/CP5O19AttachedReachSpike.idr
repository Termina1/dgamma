module DGamma.CP5O19AttachedReachSpike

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

%default total
%unbound_implicits off

||| Choose the actual reached native edge at the unchanged *local* position
||| and authenticate its all-action origin at that exact source coordinate.
||| No equality of action values is used to locate an edge.
export
0 o19ReplayRelativeOccurrence :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {first, sourceLast, targetLast, a, b, c, d : SystemState name key value world error} ->
  {source : Transitions first sourceLast} -> {target : Transitions first targetLast} ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  (sourcePrefix : Transitions first a) -> (sourcePart : Transitions a b) -> (sourceSuffix : Transitions b sourceLast) ->
  (targetPrefix : Transitions first c) -> (targetPart : Transitions c d) -> (targetSuffix : Transitions d targetLast) ->
  appendTransitions sourcePrefix (appendTransitions sourcePart sourceSuffix) = source ->
  appendTransitions targetPrefix (appendTransitions targetPart targetSuffix) = target ->
  transitionCount targetPart = transitionCount sourcePart ->
  ((index : Nat) -> LT index (transitionCount targetPart) ->
    o19SitesPull (o19CrossingSites chain) (transitionCount targetPrefix + index) = transitionCount sourcePrefix + index) ->
  {action : Action name key value world error} -> (old : LocatedActionOccurrence action sourcePart) ->
  (reached : LocatedActionOccurrence action targetPart ** locatedActionOrdinal reached = locatedActionOrdinal old)
o19ReplayRelativeOccurrence {source} {target} chain sourcePrefix sourcePart sourceSuffix targetPrefix targetPart targetSuffix
  sourceExact targetExact count positions {action} old =
  case o19SelectOrdinal targetPart (locatedActionOrdinal old)
    (replace {p = LT (locatedActionOrdinal old)} (sym count) (o19LocatedOrdinalBound old)) of
    MkO19OccurrenceAt reachedAction atTarget sameOrdinal =>
      case o19EmbedLocatedTagged source sourcePrefix sourcePart sourceSuffix sourceExact old of
        (sourceHit ** (sourceOrdinal, sourceTag)) =>
          case o19EmbedLocatedTagged target targetPrefix targetPart targetSuffix targetExact atTarget of
            (targetHit ** (targetOrdinal, targetTag)) =>
              finish atTarget sameOrdinal sourceHit targetHit
                (trans (o19FiniteSiteOrigin chain targetHit)
                  (trans (cong (o19SitesPull (o19CrossingSites chain)) targetOrdinal)
                    (trans (positions (locatedActionOrdinal atTarget) (o19LocatedOrdinalBound atTarget))
                      (trans (cong (transitionCount sourcePrefix +) sameOrdinal) (sym sourceOrdinal)))))
  where
    0 finish : {reachedAction : Action name key value world error} ->
      (atTarget : LocatedActionOccurrence reachedAction targetPart) -> locatedActionOrdinal atTarget = locatedActionOrdinal old ->
      (sourceHit : LocatedActionOccurrence action source) ->
      (targetHit : LocatedActionOccurrence reachedAction target) ->
      locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) targetHit) = locatedActionOrdinal sourceHit ->
      (reached : LocatedActionOccurrence action targetPart ** locatedActionOrdinal reached = locatedActionOrdinal old)
    finish atTarget sameOrdinal sourceHit targetHit ordinal =
      case o19SamePhysicalLabels
        (replace {p = \n => O19PhysicalAt (locatedTransition (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) targetHit)) n source}
          ordinal (o19LocatedPhysical (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) targetHit)))
        (o19LocatedPhysical sourceHit) of
          (actions, _, _) => retag atTarget sameOrdinal
            (trans (sym (locatedAction (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) targetHit)))
              (trans actions (locatedAction sourceHit)))
      where
        0 retag : {a1 : Action name key value world error} ->
          (loc : LocatedActionOccurrence a1 targetPart) -> locatedActionOrdinal loc = locatedActionOrdinal old -> a1 = action ->
          (reached : LocatedActionOccurrence action targetPart ** locatedActionOrdinal reached = locatedActionOrdinal old)
        retag loc exact Refl = (loc ** exact)

||| Factor the exact full trace at the native edge of a segment occurrence;
||| the state in the result is that edge's own input, not a copied state.
export
0 o19FullOccurrenceCut :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, enter, exit, last : SystemState name key value world error} ->
  (global : Transitions first last) -> (earlier : Transitions first enter) ->
  (segment : Transitions enter exit) -> (later : Transitions exit last) ->
  appendTransitions earlier (appendTransitions segment later) = global ->
  {action : Action name key value world error} -> (local : LocatedActionOccurrence action segment) ->
  appendTransitions (appendTransitions earlier (beforeActionOccurrence local))
    (MoreTransitions (locatedTransition local) (appendTransitions (afterActionOccurrence local) later)) = global
o19FullOccurrenceCut global earlier segment later exact
  (MkLocatedActionOccurrence _ _ inside step rest _ cut) =
    trans (appendTransitionsAssociative earlier inside (MoreTransitions step (appendTransitions rest later)))
      (trans (cong (appendTransitions earlier)
        (trans (sym (appendTransitionsAssociative inside (MoreTransitions step rest) later))
          (cong (\serial => appendTransitions serial later) cut))) exact)

||| Recover the reached checked control's own fiber and preserve immutable
||| metadata, not the entire function-valued fiber, across the two cuts.
export
0 o19ReplayControlMetadata :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {first, sourceLast, targetLast, a, b, c, d : SystemState name key value world error} ->
  (source : Transitions first sourceLast) -> (target : Transitions first targetLast) ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  (sourceBundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (targetBundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq target) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  (sourcePrefix : Transitions first a) -> (sourcePart : Transitions a b) -> (sourceSuffix : Transitions b sourceLast) ->
  (targetPrefix : Transitions first c) -> (targetPart : Transitions c d) -> (targetSuffix : Transitions d targetLast) ->
  appendTransitions sourcePrefix (appendTransitions sourcePart sourceSuffix) = source ->
  appendTransitions targetPrefix (appendTransitions targetPart targetSuffix) = target ->
  (controlled : name) -> {action : Action name key value world error} -> O19LocalControl controlled action ->
  (old : LocatedActionOccurrence action sourcePart) -> (reached : LocatedActionOccurrence action targetPart) ->
  (oldFiber : Fiber name key value world error) ->
  lookupFiber @{nameEq} controlled (registry (actionBeforeState old)) = Just oldFiber ->
  (reachedFiber : Fiber name key value world error **
    (lookupFiber @{nameEq} controlled (registry (actionBeforeState reached)) = Just reachedFiber,
      (fiberParent oldFiber, fiberComponent oldFiber) = (fiberParent reachedFiber, fiberComponent reachedFiber)))
o19ReplayControlMetadata nameEq keyEq protocol source target chain sourceBundle targetBundle unique
  sourcePrefix sourcePart sourceSuffix targetPrefix targetPart targetSuffix sourceExact targetExact controlled control old reached oldFiber oldFound =
  case o19AlignedControlSourceFiber nameEq keyEq controlled (locatedTransition reached)
    (fst (alignedAppendSplit (MoreTransitions (locatedTransition reached) NoTransitions)
      (appendTransitions (afterActionOccurrence reached) targetSuffix)
      (snd (alignedAppendSplit (appendTransitions targetPrefix (beforeActionOccurrence reached))
        (MoreTransitions (locatedTransition reached) (appendTransitions (afterActionOccurrence reached) targetSuffix))
        (replace {p = AlignedTransitions name key world error value nameEq keyEq}
          (sym (o19FullOccurrenceCut target targetPrefix targetPart targetSuffix targetExact reached)) (replayAligned targetBundle))))))
    control (locatedAction reached) of
      (fiber ** found) => (fiber ** (found,
        o19ReplayCutMetadata nameEq keyEq protocol source target chain
          (appendTransitions sourcePrefix (beforeActionOccurrence old))
          (MoreTransitions (locatedTransition old) (appendTransitions (afterActionOccurrence old) sourceSuffix))
          (o19FullOccurrenceCut source sourcePrefix sourcePart sourceSuffix sourceExact old)
          (appendTransitions targetPrefix (beforeActionOccurrence reached))
          (MoreTransitions (locatedTransition reached) (appendTransitions (afterActionOccurrence reached) targetSuffix))
          (o19FullOccurrenceCut target targetPrefix targetPart targetSuffix targetExact reached)
          sourceBundle targetBundle unique controlled oldFiber fiber oldFound found))

||| Rebuild a shared-key release using the moved native ORemove and the
||| reached lookup recovered from that same checked edge. The original key
||| belongs to both declarations; immutable component equality transfers
||| child membership without any equality of the whole fiber.
export
0 o19ReplayAttachedRelease :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {first, sourceLast, targetLast, a, b, c, d : SystemState name key value world error} ->
  (source : Transitions first sourceLast) -> (target : Transitions first targetLast) ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  (sourceBundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (targetBundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq target) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  (sourcePrefix : Transitions first a) -> (sourceCore : Transitions a b) -> (sourceSuffix : Transitions b sourceLast) ->
  (targetPrefix : Transitions first c) -> (targetCore : Transitions c d) -> (targetSuffix : Transitions d targetLast) ->
  appendTransitions sourcePrefix (appendTransitions sourceCore sourceSuffix) = source ->
  appendTransitions targetPrefix (appendTransitions targetCore targetSuffix) = target ->
  transitionCount targetCore = transitionCount sourceCore ->
  ((index : Nat) -> LT index (transitionCount targetCore) ->
    o19SitesPull (o19CrossingSites chain) (transitionCount targetPrefix + index) = transitionCount sourcePrefix + index) ->
  {owner : name} -> {component : Component key value world error} ->
  (original : AttachedRelease name key world error value nameEq owner sourceCore component) ->
  (reached : AttachedRelease name key world error value nameEq owner targetCore component **
    locatedActionOrdinal (releaseOccurrence reached) = locatedActionOrdinal (releaseOccurrence original))
o19ReplayAttachedRelease nameEq keyEq protocol source target chain sourceBundle targetBundle unique
  sourcePrefix sourceCore sourceSuffix targetPrefix targetCore targetSuffix sourceExact targetExact counts positions original =
  case o19ReplayRelativeOccurrence chain sourcePrefix sourceCore sourceSuffix targetPrefix targetCore targetSuffix
      sourceExact targetExact counts positions (releaseOccurrence original) of
    (reached ** ordinal) =>
      case o19ReplayControlMetadata nameEq keyEq protocol source target chain sourceBundle targetBundle unique
        sourcePrefix sourceCore sourceSuffix targetPrefix targetCore targetSuffix sourceExact targetExact
        (releasedChild original) LocalRemove (releaseOccurrence original) reached (releasedFiber original) (releaseFound original) of
          (fiber ** (found, immutable)) =>
            (MkAttachedRelease (releasedChild original) fiber reached found
              (trans (sym (cong fst immutable)) (releaseParent original)) (sharedProvision original)
              (replace {p = \component => Elem (sharedProvision original) (dependencies (componentProvisions component))}
                (cong snd immutable) (childDeclares original)) (rootDeclares original) ** ordinal)

||| Rebuild the tail in native order. Prior roots are advanced only by the
||| two actual corresponding Insert heads; Retire and Remove preserve that
||| shared ordered history and refer to their own checked reached lookup.
export
0 o19ReplayForcedBundle :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {first, sourceLast, targetLast, a, b, c, d, coreStart, coreEnd, movedStart, movedEnd : SystemState name key value world error} ->
  (source : Transitions first sourceLast) -> (target : Transitions first targetLast) ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  (sourceBundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (targetBundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq target) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  {owner : name} -> {roots : List name} ->
  {core : Transitions coreStart coreEnd} -> {movedCore : Transitions movedStart movedEnd} ->
  ({component : Component key value world error} -> AttachedRelease name key world error value nameEq owner core component ->
    AttachedRelease name key world error value nameEq owner movedCore component) ->
  (sourcePrefix : Transitions first a) -> (tail : Transitions a b) -> (sourceSuffix : Transitions b sourceLast) ->
  (targetPrefix : Transitions first c) -> (movedTail : Transitions c d) -> (targetSuffix : Transitions d targetLast) ->
  appendTransitions sourcePrefix (appendTransitions tail sourceSuffix) = source ->
  appendTransitions targetPrefix (appendTransitions movedTail targetSuffix) = target ->
  o19ActionWord movedTail = o19ActionWord tail ->
  OrderedForcedRootBundle nameEq owner core roots tail -> OrderedForcedRootBundle nameEq owner movedCore roots movedTail
o19ReplayForcedBundle nameEq keyEq protocol source target chain sourceBundle targetBundle unique relocate
  sourcePrefix _ sourceSuffix targetPrefix NoTransitions targetSuffix sourceExact targetExact words grammar = ForcedBundleEnd
o19ReplayForcedBundle nameEq keyEq protocol source target chain sourceBundle targetBundle unique relocate
  sourcePrefix _ sourceSuffix targetPrefix (MoreTransitions moved movedRest) targetSuffix sourceExact targetExact words ForcedBundleEnd =
  void (uninhabited (cong length words))
o19ReplayForcedBundle nameEq keyEq protocol source target chain sourceBundle targetBundle unique {owner} {roots} {core} {movedCore} relocate
  sourcePrefix _ sourceSuffix targetPrefix (MoreTransitions moved movedRest) targetSuffix sourceExact targetExact words
  (ForcedBundleInsert root component original rest inserted reason tail) =
    ForcedBundleInsert root component moved movedRest (trans (fst (consInjective words)) inserted)
      (moveReason reason)
      (o19ReplayForcedBundle nameEq keyEq protocol source target chain sourceBundle targetBundle unique relocate
        (appendTransitions sourcePrefix (MoreTransitions original NoTransitions)) rest sourceSuffix
        (appendTransitions targetPrefix (MoreTransitions moved NoTransitions)) movedRest targetSuffix
        (trans (appendTransitionsAssociative sourcePrefix (MoreTransitions original NoTransitions) (appendTransitions rest sourceSuffix)) sourceExact)
        (trans (appendTransitionsAssociative targetPrefix (MoreTransitions moved NoTransitions) (appendTransitions movedRest targetSuffix)) targetExact)
        (snd (consInjective words)) tail)
  where
    0 moveReason : AttachedReason nameEq owner core roots component -> AttachedReason nameEq owner movedCore roots component
    moveReason (KeyReleased release) = KeyReleased (relocate release)
    moveReason (EarlierForcedRoot earlier) = EarlierForcedRoot earlier
o19ReplayForcedBundle nameEq keyEq protocol source target chain sourceBundle targetBundle unique relocate
  sourcePrefix _ sourceSuffix targetPrefix (MoreTransitions moved movedRest) targetSuffix sourceExact targetExact words
  (ForcedBundleRetire root oldFiber original rest bundled found parent controlled tail) =
    case o19ReplayControlMetadata nameEq keyEq protocol source target chain sourceBundle targetBundle unique
      sourcePrefix (MoreTransitions original rest) sourceSuffix
      targetPrefix (MoreTransitions moved movedRest) targetSuffix sourceExact targetExact root LocalRetire
      (MkLocatedActionOccurrence _ _ NoTransitions original rest controlled Refl)
      (MkLocatedActionOccurrence _ _ NoTransitions moved movedRest (trans (fst (consInjective words)) controlled) Refl)
      oldFiber found of
        (fiber ** (reachedFound, immutable)) =>
          ForcedBundleRetire root fiber moved movedRest bundled reachedFound
            (trans (sym (cong fst immutable)) parent) (trans (fst (consInjective words)) controlled)
            (o19ReplayForcedBundle nameEq keyEq protocol source target chain sourceBundle targetBundle unique relocate
              (appendTransitions sourcePrefix (MoreTransitions original NoTransitions)) rest sourceSuffix
              (appendTransitions targetPrefix (MoreTransitions moved NoTransitions)) movedRest targetSuffix
              (trans (appendTransitionsAssociative sourcePrefix (MoreTransitions original NoTransitions) (appendTransitions rest sourceSuffix)) sourceExact)
              (trans (appendTransitionsAssociative targetPrefix (MoreTransitions moved NoTransitions) (appendTransitions movedRest targetSuffix)) targetExact)
              (snd (consInjective words)) tail)
o19ReplayForcedBundle nameEq keyEq protocol source target chain sourceBundle targetBundle unique relocate
  sourcePrefix _ sourceSuffix targetPrefix (MoreTransitions moved movedRest) targetSuffix sourceExact targetExact words
  (ForcedBundleRemove root oldFiber original rest bundled found parent controlled tail) =
    case o19ReplayControlMetadata nameEq keyEq protocol source target chain sourceBundle targetBundle unique
      sourcePrefix (MoreTransitions original rest) sourceSuffix
      targetPrefix (MoreTransitions moved movedRest) targetSuffix sourceExact targetExact root LocalRemove
      (MkLocatedActionOccurrence _ _ NoTransitions original rest controlled Refl)
      (MkLocatedActionOccurrence _ _ NoTransitions moved movedRest (trans (fst (consInjective words)) controlled) Refl)
      oldFiber found of
        (fiber ** (reachedFound, immutable)) =>
          ForcedBundleRemove root fiber moved movedRest bundled reachedFound
            (trans (sym (cong fst immutable)) parent) (trans (fst (consInjective words)) controlled)
            (o19ReplayForcedBundle nameEq keyEq protocol source target chain sourceBundle targetBundle unique relocate
              (appendTransitions sourcePrefix (MoreTransitions original NoTransitions)) rest sourceSuffix
              (appendTransitions targetPrefix (MoreTransitions moved NoTransitions)) movedRest targetSuffix
              (trans (appendTransitionsAssociative sourcePrefix (MoreTransitions original NoTransitions) (appendTransitions rest sourceSuffix)) sourceExact)
              (trans (appendTransitionsAssociative targetPrefix (MoreTransitions moved NoTransitions) (appendTransitions movedRest targetSuffix)) targetExact)
              (snd (consInjective words)) tail)

||| W25 on body coordinates: both native core prefixes include their actual
||| Begin, so the complete-right-band coordinate is S index (not index).
export
0 o19RightBodySitePull :
  (sites : List Nat) -> (start, width, bodySize, sourceStart, sourcePrefix, targetPrefix : Nat) ->
  sites = o19ColumnSites start width (S bodySize) ->
  sourceStart = start + width -> sourcePrefix = S sourceStart -> targetPrefix = S start ->
  (index : Nat) -> LT index bodySize ->
  o19SitesPull sites (targetPrefix + index) = sourcePrefix + index
o19RightBodySitePull sites start width bodySize sourceStart sourcePrefix targetPrefix siteExact sourceAt sourceCut targetCut index bounded =
  trans (cong2 o19SitesPull siteExact (trans (cong (+ index) targetCut) (plusSuccRightSucc start index)))
    (trans (o19ColumnRightPhysicalPull start width (S bodySize) (S index) (LTESucc bounded))
      (trans (sym (plusSuccRightSucc (start + width) index))
        (cong (+ index) (trans (cong S (sym sourceAt)) (sym sourceCut)))))

||| Split the actual reached right body by its original core and tail words,
||| then replay their production grammar against native aligned cuts. Only
||| the core's shorter range is needed for physically relocating releases.
export
0 o19ReplaySelectedAttachedBody :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {first, sourceLast : SystemState name key value world error} -> (source : Transitions first sourceLast) ->
  {left, right : name} ->
  (leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq left source) ->
  (rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq right source) ->
  (ordered : BlockBefore name key world error value nameEq keyEq source left right leftBlock rightBlock) ->
  transitionCount (betweenBlocks ordered) = 0 ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  (attached : O19SelectedAttachedBody name key world error value nameEq right left (blockBody rightBlock)) ->
  (columns : O19ExpandedColumns name key world error value protocol nameEq keyEq source (traceBeforeBlock leftBlock)
    (o19ActionWord (actorBlockTrace leftBlock)) (o19ActionWord (actorBlockTrace rightBlock)) (o19ActionWord (traceAfterBlock rightBlock))) ->
  (range : O19BeginRange name key world error value nameEq keyEq right (columnRight (expandedColumns columns)) (o19ActionWord (blockBody rightBlock))) ->
  ActorLifecycleOnly nameEq right (rangeBody range)
o19ReplaySelectedAttachedBody nameEq keyEq protocol source leftBlock rightBlock ordered adjacent bundle unique attached columns range =
  consume (o19CutByWord (o19ActionWord (attachedCore attached)) (o19ActionWord (attachedTail attached)) (rangeBody range)
    (trans (rangeBodyWord range) (trans (cong o19ActionWord (sym (attachedCutExact attached)))
      (o19ActionWordAppend (attachedCore attached) (attachedTail attached)))))
  where
    0 consume : (cut : O19WordCut name key world error value (o19ActionWord (attachedCore attached))
      (o19ActionWord (attachedTail attached)) (rangeBody range)) -> ActorLifecycleOnly nameEq right (rangeBody range)
    consume cut = replace {p = ActorLifecycleOnly nameEq right} (cutDecomposition cut)
      (ActorWithForcedRoots (cutPrefix cut)
        (o19ReplayCoreGrammar nameEq keyEq protocol source (cursorTrace (columnCursor (expandedColumns columns)))
          (cursorDerivation (columnCursor (expandedColumns columns))) bundle (cursorBundle (columnCursor (expandedColumns columns))) unique right
          (prefixToBlockOpening rightBlock) (attachedCore attached) (appendTransitions (attachedTail attached) (traceAfterBlock rightBlock))
          (appendTransitions (traceBeforeBlock leftBlock) (MoreTransitions (beginTransition (rangeOpening range)) NoTransitions))
          (cutPrefix cut) (appendTransitions (cutSuffix cut) (columnRest (expandedColumns columns)))
          originalCoreCut reachedCoreCut (cutLeftWord cut) (attachedSourceCore attached))
        (cutSuffix cut)
        (o19ReplayForcedBundle nameEq keyEq protocol source (cursorTrace (columnCursor (expandedColumns columns)))
          (cursorDerivation (columnCursor (expandedColumns columns))) bundle (cursorBundle (columnCursor (expandedColumns columns))) unique
          relocate
          (appendTransitions (prefixToBlockOpening rightBlock) (attachedCore attached)) (attachedTail attached) (traceAfterBlock rightBlock)
          (appendTransitions (appendTransitions (traceBeforeBlock leftBlock) (MoreTransitions (beginTransition (rangeOpening range)) NoTransitions))
            (cutPrefix cut)) (cutSuffix cut) (columnRest (expandedColumns columns))
          (trans (appendTransitionsAssociative (prefixToBlockOpening rightBlock) (attachedCore attached)
            (appendTransitions (attachedTail attached) (traceAfterBlock rightBlock))) originalCoreCut)
          (trans (appendTransitionsAssociative
            (appendTransitions (traceBeforeBlock leftBlock) (MoreTransitions (beginTransition (rangeOpening range)) NoTransitions))
            (cutPrefix cut) (appendTransitions (cutSuffix cut) (columnRest (expandedColumns columns)))) reachedCoreCut)
          (cutRightWord cut) (attachedSourceTail attached)))
      where
        0 originalCoreCut : appendTransitions (prefixToBlockOpening rightBlock) (appendTransitions (attachedCore attached)
          (appendTransitions (attachedTail attached) (traceAfterBlock rightBlock))) = source
        originalCoreCut = trans (cong (appendTransitions (prefixToBlockOpening rightBlock))
          (trans (sym (appendTransitionsAssociative (attachedCore attached) (attachedTail attached) (traceAfterBlock rightBlock)))
            (cong (\serial => appendTransitions serial (traceAfterBlock rightBlock)) (attachedCutExact attached))))
          (trans (appendTransitionsAssociative (traceBeforeBlock rightBlock) (MoreTransitions (beginTransition (blockOpening rightBlock)) NoTransitions)
            (appendTransitions (blockBody rightBlock) (traceAfterBlock rightBlock))) (blockDecomposition rightBlock))
        0 reachedCoreCut : appendTransitions (appendTransitions (traceBeforeBlock leftBlock) (MoreTransitions (beginTransition (rangeOpening range)) NoTransitions))
          (appendTransitions (cutPrefix cut) (appendTransitions (cutSuffix cut) (columnRest (expandedColumns columns)))) =
          cursorTrace (columnCursor (expandedColumns columns))
        reachedCoreCut = trans (cong (appendTransitions (appendTransitions (traceBeforeBlock leftBlock)
          (MoreTransitions (beginTransition (rangeOpening range)) NoTransitions)))
          (trans (sym (appendTransitionsAssociative (cutPrefix cut) (cutSuffix cut) (columnRest (expandedColumns columns))))
            (cong (\serial => appendTransitions serial (columnRest (expandedColumns columns))) (cutDecomposition cut))))
          (trans (appendTransitionsAssociative (traceBeforeBlock leftBlock) (MoreTransitions (beginTransition (rangeOpening range)) NoTransitions)
            (appendTransitions (rangeBody range) (columnRest (expandedColumns columns))))
            (trans (cong (\serial => appendTransitions (traceBeforeBlock leftBlock) (appendTransitions serial (columnRest (expandedColumns columns))))
              (rangeDecomposition range)) (columnDecomposition (expandedColumns columns))))
        0 counts : transitionCount (cutPrefix cut) = transitionCount (attachedCore attached)
        counts = trans (cutLeftCount cut) (o19ActionWordLength (attachedCore attached))
        0 positions : (index : Nat) -> LT index (transitionCount (cutPrefix cut)) ->
          o19SitesPull (o19CrossingSites (cursorDerivation (columnCursor (expandedColumns columns))))
            (transitionCount (appendTransitions (traceBeforeBlock leftBlock) (MoreTransitions (beginTransition (rangeOpening range)) NoTransitions)) + index) =
          transitionCount (prefixToBlockOpening rightBlock) + index
        positions index bound =
          o19RightBodySitePull (o19CrossingSites (cursorDerivation (columnCursor (expandedColumns columns))))
            (transitionCount (traceBeforeBlock leftBlock)) (actorBlockTransitionCount leftBlock) (transitionCount (blockBody rightBlock))
            (transitionCount (traceBeforeBlock rightBlock)) (transitionCount (prefixToBlockOpening rightBlock))
            (transitionCount (appendTransitions (traceBeforeBlock leftBlock) (MoreTransitions (beginTransition (rangeOpening range)) NoTransitions)))
            (trans (expandedColumnSites columns) (cong2 (o19ColumnSites (transitionCount (traceBeforeBlock leftBlock)))
              (o19ActionWordLength (actorBlockTrace leftBlock)) (o19ActionWordLength (actorBlockTrace rightBlock))))
            (o19AdjacentBlockStartCount leftBlock rightBlock ordered adjacent)
            (transitionPrefixLength (traceBeforeBlock rightBlock) (beginTransition (blockOpening rightBlock)))
            (transitionPrefixLength (traceBeforeBlock leftBlock) (beginTransition (rangeOpening range))) index
            (replace {p = LT index} (trans (sym (o19TransitionCountAppend (attachedCore attached) (attachedTail attached)))
              (cong transitionCount (attachedCutExact attached)))
              (transitive (replace {p = LT index} counts bound) (lteAddRight (transitionCount (attachedCore attached)))))
        0 relocate : {component : Component key value world error} ->
          AttachedRelease name key world error value nameEq right (attachedCore attached) component ->
          AttachedRelease name key world error value nameEq right (cutPrefix cut) component
        relocate release = case o19ReplayAttachedRelease nameEq keyEq protocol source (cursorTrace (columnCursor (expandedColumns columns)))
          (cursorDerivation (columnCursor (expandedColumns columns))) bundle (cursorBundle (columnCursor (expandedColumns columns))) unique
          (prefixToBlockOpening rightBlock) (attachedCore attached) (appendTransitions (attachedTail attached) (traceAfterBlock rightBlock))
          (appendTransitions (traceBeforeBlock leftBlock) (MoreTransitions (beginTransition (rangeOpening range)) NoTransitions))
          (cutPrefix cut) (appendTransitions (cutSuffix cut) (columnRest (expandedColumns columns)))
          originalCoreCut reachedCoreCut counts positions release of
            (reached ** ordinal) => reached

export
0 o19LocatedReachedFromGrammar :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) -> (selected : name) ->
  {first, sourceLast, targetLast, before, rangeEnd : SystemState name key value world error} ->
  (source : Transitions first sourceLast) -> (target : Transitions first targetLast) ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  (sourceBundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq selected source) ->
  (earlier : Transitions first before) -> (middle : Transitions before rangeEnd) -> (later : Transitions rangeEnd targetLast) ->
  (exact : appendTransitions earlier (appendTransitions middle later) = target) ->
  (range : O19BeginRange name key world error value nameEq keyEq selected middle (o19ActionWord (blockBody block))) ->
  ActorLifecycleOnly nameEq selected (rangeBody range) ->
  NoLifecycleBy selected earlier -> NoLifecycleBy selected later ->
  LocatedOpenEpisodeBlock name key world error value nameEq keyEq selected target
o19LocatedReachedFromGrammar {before} {rangeEnd} {sourceLast} {targetLast} nameEq keyEq protocol selected source target chain
  sourceBundle block earlier middle later exact range grammar noEarlier noLater =
  MkLocatedOpenEpisodeBlock before (rangeStart range) rangeEnd earlier (rangeOpening range) (rangeBody range)
    (o19BeginRangeInstalled nameEq keyEq selected middle (o19ActionWord (blockBody block)) range
      (fst (o19NoUnloadAppendSplit selected middle later
        (snd (o19NoUnloadAppendSplit selected earlier (appendTransitions middle later)
          (replace {p = NoParentUnload selected} (sym exact)
            (o19NoUnloadFromOrigins selected source target (\occurrence => replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) occurrence)
              (o19OriginalBlockNoUnload nameEq keyEq selected source block))))))))
    grammar later noEarlier noLater
    (trans (sym (o19SupportedActiveObserved nameEq selected sourceLast targetLast
      (lookupFiber @{nameEq} selected (registry sourceLast)) (lookupFiber @{nameEq} selected (registry targetLast)) Refl Refl
      (controlPointwise (replayedControls (o19FiniteEndpoint nameEq keyEq chain (replayFinalWellFormed sourceBundle))) selected)))
      (blockActiveAtFinal block)) reachedExact
  where
    0 reachedExact : appendTransitions earlier (MoreTransitions (beginTransition (rangeOpening range))
      (appendTransitions (rangeBody range) later)) = target
    reachedExact = trans (cong (\segment => appendTransitions earlier (appendTransitions segment later)) (rangeDecomposition range)) exact

export
0 o19ReachSelectedAttachedPair :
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
  O19ReachedCorePair name key world error value nameEq keyEq left right (cursorTrace (columnCursor (expandedColumns columns)))
o19ReachSelectedAttachedPair {left} {right} nameEq keyEq protocol source leftBlock rightBlock ordered adjacent bundle unique leftCore attached columns =
  consumeCut (o19ColumnLeftCut (traceBeforeBlock leftBlock) (o19ActionWord (actorBlockTrace leftBlock))
    (o19ActionWord (actorBlockTrace rightBlock)) (o19ActionWord (traceAfterBlock rightBlock)) run)
  where
    0 run : O19ColumnRun name key world error value protocol nameEq keyEq source (traceBeforeBlock leftBlock)
      (o19ActionWord (actorBlockTrace leftBlock)) (o19ActionWord (actorBlockTrace rightBlock)) (o19ActionWord (traceAfterBlock rightBlock))
    run = expandedColumns columns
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
            movedRightCore = o19LocatedReachedFromGrammar nameEq keyEq protocol right source (cursorTrace (columnCursor run)) (cursorDerivation (columnCursor run))
              bundle rightBlock
              (traceBeforeBlock leftBlock) (columnRight run) (columnRest run) (columnDecomposition run) rightRange
              (o19ReplaySelectedAttachedBody nameEq keyEq protocol source leftBlock rightBlock ordered adjacent bundle unique attached columns rightRange)
              (fst (fst (o19ExpandedOutsideLifecycle leftBlock rightBlock ordered run cut)))
              (snd (fst (o19ExpandedOutsideLifecycle leftBlock rightBlock ordered run cut)))
            0 leftDecomposition : appendTransitions (appendTransitions (traceBeforeBlock leftBlock) (columnRight run))
              (appendTransitions (cutPrefix cut) (cutSuffix cut)) = cursorTrace (columnCursor run)
            leftDecomposition = trans (appendTransitionsAssociative (traceBeforeBlock leftBlock) (columnRight run)
              (appendTransitions (cutPrefix cut) (cutSuffix cut)))
              (o19ColumnCutDecomposition (traceBeforeBlock leftBlock) (o19ActionWord (actorBlockTrace leftBlock))
                (o19ActionWord (actorBlockTrace rightBlock)) (o19ActionWord (traceAfterBlock rightBlock)) run cut)
            0 movedLeftCore : LocatedOpenEpisodeBlock name key world error value nameEq keyEq left (cursorTrace (columnCursor run))
            movedLeftCore = o19LocatedReachedFromGrammar nameEq keyEq protocol left source (cursorTrace (columnCursor run)) (cursorDerivation (columnCursor run))
              bundle leftBlock (appendTransitions (traceBeforeBlock leftBlock) (columnRight run)) (cutPrefix cut) (cutSuffix cut)
              leftDecomposition leftRange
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
              (fst (snd (o19ExpandedOutsideLifecycle leftBlock rightBlock ordered run cut)))
              (snd (snd (o19ExpandedOutsideLifecycle leftBlock rightBlock ordered run cut)))

||| Same-chain one-sided production attachment; neither reached grammar nor
||| reached lookup is a caller hypothesis. The other block is root-free.
export
0 o19OperationalTwoOneSidedAttached :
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
  O19LocalLabels (O19OwnedPaperLabel (actorLeft swap)) (actorBlockTrace (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))) ->
  O19SelectedAttachedBody name key world error value nameEq (actorRight swap) (actorLeft swap)
    (blockBody (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) ->
  (O19AtMostOneExternalBlock nameEq (actorBlockTrace (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)))
      (actorBlockTrace (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))),
   OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks bundle safety)
o19OperationalTwoOneSidedAttached nameEq keyEq protocol swap source blocks bundle safety unique twoActors leftCore leftLabels attached =
  (o19SanctionedCoreLeftOneExternal nameEq swap safety leftCore,
    assemble (o19OneSidedSelectedColumns nameEq keyEq protocol swap source blocks bundle safety unique leftLabels attached))
  where
    0 wholeAndRun :
      (result : O19ExpandedColumns name key world error value protocol nameEq keyEq source
        (traceBeforeBlock (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)))
        (o19ActionWord (actorBlockTrace (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))))
        (o19ActionWord (actorBlockTrace (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))))
        (o19ActionWord (traceAfterBlock (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))))) ->
      (whole : O19WholeBlockUnconditionalObligation name key world error value nameEq keyEq protocol swap source blocks bundle safety unique **
        expandedRun whole = expandedColumns result)
    wholeAndRun result =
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
    0 assemble : (columns : O19ExpandedColumns name key world error value protocol nameEq keyEq source
      (traceBeforeBlock (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)))
      (o19ActionWord (actorBlockTrace (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))))
      (o19ActionWord (actorBlockTrace (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))))
      (o19ActionWord (traceAfterBlock (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))))) ->
      OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks bundle safety
    assemble columns = apply columns (wholeAndRun columns)
      where
        0 apply : (result : O19ExpandedColumns name key world error value protocol nameEq keyEq source
          (traceBeforeBlock (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)))
          (o19ActionWord (actorBlockTrace (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))))
          (o19ActionWord (actorBlockTrace (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))))
          (o19ActionWord (traceAfterBlock (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))))) ->
          (whole : O19WholeBlockUnconditionalObligation name key world error value nameEq keyEq protocol swap source blocks bundle safety unique **
            expandedRun whole = expandedColumns result) ->
          OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks bundle safety
        apply result (whole ** sameRun) = o19ExpandedOperationalFromPackages nameEq keyEq protocol swap source blocks bundle safety unique whole
          (o19ReachedFromTwoCorePair nameEq keyEq protocol swap source blocks bundle safety unique whole twoActors
            (replace {p = \run => O19ReachedCorePair name key world error value nameEq keyEq (actorLeft swap) (actorRight swap) (cursorTrace (columnCursor run))}
              (sym sameRun) (o19ReachSelectedAttachedPair nameEq keyEq protocol source
                (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))
                (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))
                (safetyBlocksOrdered safety) (safetyBlocksAdjacent safety) bundle unique leftCore attached result)))

||| Numerical boundaries of the actual located result, witnessed where
||| its constructor is visible; no reduction through an opaque export.
export
0 o19LocatedReachedGrammarCounts :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) -> (selected : name) ->
  {first, sourceLast, targetLast, before, rangeEnd : SystemState name key value world error} ->
  (source : Transitions first sourceLast) -> (target : Transitions first targetLast) ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  (sourceBundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq selected source) ->
  (earlier : Transitions first before) -> (middle : Transitions before rangeEnd) -> (later : Transitions rangeEnd targetLast) ->
  (exact : appendTransitions earlier (appendTransitions middle later) = target) ->
  (range : O19BeginRange name key world error value nameEq keyEq selected middle (o19ActionWord (blockBody block))) ->
  (grammar : ActorLifecycleOnly nameEq selected (rangeBody range)) ->
  (noEarlier : NoLifecycleBy selected earlier) -> (noLater : NoLifecycleBy selected later) ->
  (transitionCount (traceBeforeBlock (o19LocatedReachedFromGrammar nameEq keyEq protocol selected source target chain
    sourceBundle block earlier middle later exact range grammar noEarlier noLater)) = transitionCount earlier,
   actorBlockTransitionCount (o19LocatedReachedFromGrammar nameEq keyEq protocol selected source target chain
    sourceBundle block earlier middle later exact range grammar noEarlier noLater) = transitionCount middle)
o19LocatedReachedGrammarCounts nameEq keyEq protocol selected source target chain sourceBundle block earlier middle later exact range grammar noEarlier noLater =
  (Refl, cong transitionCount (rangeDecomposition range))
