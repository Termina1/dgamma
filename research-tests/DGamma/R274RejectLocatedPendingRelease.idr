module DGamma.R274RejectLocatedPendingRelease

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.R258RootCursor
import DGamma.R259RootRun
import DGamma.R261TargetInterval
import DGamma.R263LocatedCore
import DGamma.R263SourceBodyCut
import DGamma.R264AttachedCut
import DGamma.R264CoreCut
import DGamma.R264InteriorSource
import DGamma.R264ReadReachedSourceFinish
import DGamma.R264SourceFinish
import DGamma.R266ContinuationFor
import DGamma.R266OpeningHistory
import DGamma.R266ResidualEnd
import DGamma.R266ResidualPrefix
import DGamma.R266ResidualTerminal
import DGamma.R269LocatedSweep
import DGamma.R269OwnerOpeningContact
import DGamma.R269PrefixAdmission
import DGamma.R269SourceOwnerAt
import DGamma.R269Sweep
import DGamma.R269WalkAdmission
import DGamma.R272BlockBodySplit
import DGamma.R273PendingInterval
import DGamma.R274OriginalOpeningForeign
import DGamma.R274PendingReleaseFor
import DGamma.R274RejectPendingReleaseOnCore
import DGamma.R274RootAtOriginalCoreStart

%default total
%unbound_implicits off

||| Refute arbitrary first-pending releases on the R273 interval of the
||| actual located source read. The strict arm uses its original native
||| core and exact R269 admitted walk; the two other arms stay vacuous.
public export
0 r274RejectLocatedPendingRelease : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, sourceAt, fuel : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin sourceAt} ->
  {run : R259RootRun fuel packet} -> {word : List (Action name key value world error, RuleTag)} ->
  {block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner (cursorTrace (rootCursor packet))} ->
  (interval : R261TargetInterval ((LBegin owner, LBeginTag) :: word) run) ->
  (located : R263LocatedCore block interval) ->
  (walk : R266ContinuationFor (targetRootCursor interval) (r264ReadReachedSourceFinish nameEq keyEq located)) ->
  R269PrefixAdmission (targetRootCursor interval) (r264ReadReachedSourceFinish nameEq keyEq located) walk ->
  R274PendingReleaseFor sourceAt (targetRootCursor interval) (r264ReadReachedSourceFinish nameEq keyEq located) walk
r274RejectLocatedPendingRelease {nameEq} {keyEq} {packet} {block} {word} {owner} {root} {component} {sourceAt} interval located walk admitted =
  observe (r264ReadReachedSourceFinish nameEq keyEq located) Refl walk admitted
  where
    0 observe : {nativeBody : Transitions (blockStart block) (blockEnd block)} ->
      {cut : R263SourceBodyCut nativeBody word} -> (original : R264SourceFinish nameEq keyEq owner cut) ->
      nativeBody = blockBody block ->
      (actual : R266ContinuationFor (targetRootCursor interval) original) ->
      R269PrefixAdmission (targetRootCursor interval) original actual ->
      R274PendingReleaseFor sourceAt (targetRootCursor interval) original actual
    observe (R264BareSourceFinish _) _ actual _ = ()
    observe (R264AttachedSourceFinish _ _ _ _ (R264CoincidentBoundary _ _ _) _) _ actual _ = ()
    observe (R264AttachedSourceFinish core attached grammar _ (R264StrictInterior inside) _) bodyExact actual admission =
      r274RejectPendingReleaseOnCore {root} {owner} {component} {lo = sourceAt} {old = targetRootCursor interval} {width = length word}
        (prefixToBlockOpening block) core (appendTransitions attached (traceAfterBlock block))
        (trans (cong (appendTransitions (prefixToBlockOpening block)) (sym (appendTransitionsAssociative core attached (traceAfterBlock block))))
          (trans (cong (\segment => appendTransitions (prefixToBlockOpening block) (appendTransitions segment (traceAfterBlock block))) bodyExact)
            (r272BlockBodySplit block))) grammar (cursorBundle (rootCursor packet)) (cursorUnique (rootCursor packet))
        (r274RootAtOriginalCoreStart block (sourceContact located) (rootSite packet) (replayAligned (cursorBundle (rootCursor packet)))
          (r274OriginalOpeningForeign interval located)) (r274OriginalOpeningForeign interval located)
        (innerCoreCut inside) (r269OwnerOpeningContact located) actual
        (r269LocatedSweep interval actual admission) (r269SourceOwnerAt located)
