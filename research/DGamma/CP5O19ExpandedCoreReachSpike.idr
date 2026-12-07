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
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O19ExpandedWholeSpike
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
