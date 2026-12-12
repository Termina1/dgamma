module DGamma.R239LocatedNeighbor

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.R227AttachedRootFrame
import DGamma.R230SerialRootBegin
import DGamma.R230EmptyNeighborFinish
import DGamma.R230EmptyNeighborWindow
import DGamma.R222SerialReplayR214
import DGamma.R237SegmentedReplay
import DGamma.R239SourceTail
import DGamma.R239ReturnedTail
import DGamma.R239RegistryEndpoint
import DGamma.R239ActualEndpoint
import DGamma.R239RetiringReplay
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Actual production window on the reached base tape. The source-only
||| no-earlier-lifecycle premise is needed by this stronger window type;
||| it is not required for the local replay or endpoint agreement.
public export
0 r239ActualLocatedNeighbor : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner, actor, root : name) ->
  (component : Component key value world error) ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  (empty : componentProgram (crossingReader (r239OriginalBeginView nameEq keyEq owner actor root component input)) = []) ->
  (out : SegmentedReplay name key world error value nameEq keyEq (r239Front input)
    [LBegin actor, LAdvance actor] [OInsert root Root component] []) ->
  (0 computed : r239ReplaySourceTail nameEq keyEq actor root component input = Just out) ->
  NoLifecycleBy actor (r239Front input) ->
  LocatedOpenEpisodeBlock name key world error value nameEq keyEq actor (reachedTape out)
r239ActualLocatedNeighbor {name} {key} {world} {error} {value} nameEq keyEq owner actor root component input empty out computed noEarlier =
  replace {p = \pair => LocatedOpenEpisodeBlock name key world error value nameEq keyEq actor (DPair.snd pair)}
    (r239ActualNativeIdentity nameEq keyEq owner actor root component input empty out computed)
    (attach (r239Front input) noEarlier
      (emptyNeighborWindow nameEq keyEq root actor component (sourceAmbient input) (sourceRegistry input)
        (Fired nameEq keyEq (OInsert root Root component) OInsertTag (sourceRootChecked input))
        (sourceOpening input) (r239OriginalBeginView nameEq keyEq owner actor root component input) (sourceFinish input) (r239LicenseFromSource nameEq keyEq owner actor root component input empty)))
  where
    0 joinNo : {first, cut, end : SystemState name key value world error} ->
      {front : Transitions first cut} -> {tail : Transitions cut end} ->
      NoLifecycleBy actor front -> NoLifecycleBy actor tail -> NoLifecycleBy actor (appendTransitions front tail)
    joinNo NoLifecycleByEnd suffix = suffix
    joinNo {tail} (NoLifecycleByStep edge rest no more) suffix =
      NoLifecycleByStep edge (appendTransitions rest tail) no (joinNo more suffix)

    0 attach : {first, cut, end : SystemState name key value world error} ->
      (front : Transitions first cut) -> NoLifecycleBy actor front ->
      {localRun : Transitions cut end} ->
      LocatedOpenEpisodeBlock name key world error value nameEq keyEq actor localRun ->
      LocatedOpenEpisodeBlock name key world error value nameEq keyEq actor (appendTransitions front localRun)
    attach front beforeLocal window = MkLocatedOpenEpisodeBlock (blockPreStart window) (blockStart window) (blockEnd window)
      (appendTransitions front (traceBeforeBlock window)) (blockOpening window) (blockBody window)
      (blockBodyInstalled window) (blockActorOnly window) (traceAfterBlock window)
      (joinNo beforeLocal (noEarlierLifecycle window)) (noLaterLifecycle window) (blockActiveAtFinal window)
      (trans (appendTransitionsAssociative front (traceBeforeBlock window)
        (MoreTransitions (beginTransition (blockOpening window)) (appendTransitions (blockBody window) (traceAfterBlock window))))
        (cong (appendTransitions front) (blockDecomposition window)))
