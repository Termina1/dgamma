module DGamma.R276ClassifyLeftExtension

import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.CP5O19AttachedPairsSpike
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R269LocalHit
import DGamma.R275BlockHitAt
import DGamma.R276BeyondLeftWidthOrigin
import DGamma.R276NonLifecycleAttachment
import DGamma.R276SuffixExcludesSelectedLife

%default total
%unbound_implicits off

||| Read any actual extension cell from the authoritative reached-left block.
||| Its original suffix location and the reached child/bundle classification
||| belong to the same physical cell. This observes grammar already present;
||| it is not an admission or an ownership transfer from widths alone.
public export
0 r276ClassifyLeftExtension : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {sourceOrder, targetOrder : List name} -> {swap : AdjacentActorOrderSwap name sourceOrder targetOrder} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source} ->
  {premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source} ->
  {safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises} ->
  (step : OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks premises safety) ->
  (leftIn : Elem (actorLeft swap) targetOrder) ->
  (extra : Nat) -> LT (actorBlockTransitionCount (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) + extra)
    (actorBlockTransitionCount (decomposedBlock (blockSwapBlocks step) (actorLeft swap) leftIn)) ->
  (request : Action name key value world error ** hit : LocatedActionOccurrence request (blockSwapTrace step) **
    (local : R269LocalHit (prefixThroughBlock (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) (traceAfterBlock (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)))
      (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (wholeBlockFiniteDerivation (blockSwapWholeDerivation step))) hit) **
      (locatedActionOrdinal (localHit local) = extra, isLifecycleAction (transitionAction (locatedTransition hit)) = False,
        (coreEnd : SystemState name key value world error ** core : Transitions (blockStart (decomposedBlock (blockSwapBlocks step) (actorLeft swap) leftIn)) coreEnd **
          O19AttachedEdge name key world error value nameEq (actorLeft swap) core (locatedTransition hit)))))
r276ClassifyLeftExtension {nameEq} {swap} {blocks} {safety} step leftIn extra inside =
  case o19SelectBlockOrdinal reachedLeft slot inside of
    MkO19OccurrenceAt request hit at =>
      case r276BeyondLeftWidthOrigin step leftIn hit extra at of
        (local ** localAt) =>
          (request ** hit ** local ** (localAt,
            r276NonLifecycleAttachment nameEq reachedLeft (locatedTransition hit)
              (r275BlockHitAt reachedLeft hit slot inside (sym at))
              (\(life, owner) => fst (r276SuffixExcludesSelectedLife sourceLeft sourceRight (safetyBlocksOrdered safety)
                (localHit local) (trans (cong isLifecycleAction (sym (locatedAction hit))) life))
                (trans (cong actionOwner (sym (locatedAction hit)))
                  (trans (sym (o19TransitionActorOwner (locatedTransition hit))) owner)))))
  where
    0 sourceLeft : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorLeft swap) source
    sourceLeft = decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)

    0 sourceRight : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorRight swap) source
    sourceRight = decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)

    0 reachedLeft : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorLeft swap) (blockSwapTrace step)
    reachedLeft = decomposedBlock (blockSwapBlocks step) (actorLeft swap) leftIn

    0 slot : Nat
    slot = actorBlockTransitionCount sourceLeft + extra
