module DGamma.R274WholeRightCoordinate

import Data.List
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ActualCartesianSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R274WholeRightShift

%default total
%unbound_implicits off

||| For adjacent source ranges the selected source-right coordinate r
||| reaches leftStart+r. This is the transposed coordinate, not yet a
||| field relating it to any authoritative reached owner's block width.
public export
0 r274WholeRightCoordinate : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {sourceOrder, targetOrder : List name} -> {swap : AdjacentActorOrderSwap name sourceOrder targetOrder} ->
  {initial, final, reached : SystemState name key value world error} ->
  {source : Transitions initial final} -> {target : Transitions initial reached} ->
  {blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source} ->
  {premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source} ->
  {safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises} ->
  (whole : WholeBlockSwapDerivation name key world error value protocol nameEq keyEq swap source blocks premises safety target) ->
  {request : Action name key value world error} -> (hit : LocatedActionOccurrence request target) ->
  (rightPos : Nat) -> LT rightPos (actorBlockTransitionCount (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) ->
  locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence
    (nonEmptyToFiniteAdjacentSwapDerivation (nonEmptyBlockDerivation whole))) hit) =
    transitionCount (traceBeforeBlock (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) + rightPos ->
  locatedActionOrdinal hit = transitionCount (traceBeforeBlock (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))) + rightPos
r274WholeRightCoordinate {swap} {blocks} {safety} whole hit slot bound origin =
  close (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))
    (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))
    (safetyBlocksOrdered safety) (safetyBlocksAdjacent safety) (r274WholeRightShift whole hit slot bound origin)
  where
    0 close : (l : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorLeft swap) source) ->
      (r : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorRight swap) source) ->
      (ordered : BlockBefore name key world error value nameEq keyEq source (actorLeft swap) (actorRight swap) l r) ->
      transitionCount (betweenBlocks ordered) = Z ->
      locatedActionOrdinal hit + actorBlockTransitionCount l = transitionCount (traceBeforeBlock r) + slot ->
      locatedActionOrdinal hit = transitionCount (traceBeforeBlock l) + slot
    close l r ordered adjacent shifted =
      plusRightCancel (locatedActionOrdinal hit) (transitionCount (traceBeforeBlock l) + slot) (actorBlockTransitionCount l)
        (trans shifted (trans (cong (+ slot) (o19AdjacentBlockStartCount l r ordered adjacent))
          (trans (sym (plusAssociative (transitionCount (traceBeforeBlock l)) (actorBlockTransitionCount l) slot))
            (trans (cong (transitionCount (traceBeforeBlock l) +) (plusCommutative (actorBlockTransitionCount l) slot))
              (plusAssociative (transitionCount (traceBeforeBlock l)) slot (actorBlockTransitionCount l))))))
