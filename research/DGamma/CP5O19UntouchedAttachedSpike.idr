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
