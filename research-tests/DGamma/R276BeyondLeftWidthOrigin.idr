module DGamma.R276BeyondLeftWidthOrigin

import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ReachedBlocksSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R269LocalHit
import DGamma.R275OperationalLeftStart
import DGamma.R276ActualSuffixLocation
import DGamma.R276TransposedExteriorCut
import DGamma.R276WholeSuffixPreimage

%default total
%unbound_implicits off

||| Native cells beyond the transported left width are not unidentified
||| extras: the same Whole pulls them back to the original right suffix
||| at precisely the extension offset, with their own original prestates.
public export
0 r276BeyondLeftWidthOrigin : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {sourceOrder, targetOrder : List name} -> {swap : AdjacentActorOrderSwap name sourceOrder targetOrder} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source} ->
  {premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source} ->
  {safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises} ->
  (step : OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks premises safety) ->
  (leftIn : Elem (actorLeft swap) targetOrder) ->
  {request : Action name key value world error} -> (hit : LocatedActionOccurrence request (blockSwapTrace step)) ->
  (extra : Nat) -> locatedActionOrdinal hit =
    transitionCount (traceBeforeBlock (decomposedBlock (blockSwapBlocks step) (actorLeft swap) leftIn)) + (actorBlockTransitionCount (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) + extra) ->
  (local : R269LocalHit (prefixThroughBlock (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) (traceAfterBlock (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (wholeBlockFiniteDerivation (blockSwapWholeDerivation step))) hit) **
    locatedActionOrdinal (localHit local) = extra)
r276BeyondLeftWidthOrigin {swap} {blocks} {safety} step leftIn hit extra at =
  close (r276ActualSuffixLocation originalRight origin (replace {p = LTE cut}
    (sym (trans fixed absolute)) (lteAddRight cut)))
  where
    0 originalLeft : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorLeft swap) source
    originalLeft = decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)

    0 originalRight : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorRight swap) source
    originalRight = decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)

    0 reachedLeft : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorLeft swap) (blockSwapTrace step)
    reachedLeft = decomposedBlock (blockSwapBlocks step) (actorLeft swap) leftIn

    0 cut : Nat
    cut = transitionCount (traceBeforeBlock originalRight) + actorBlockTransitionCount originalRight

    0 absolute : locatedActionOrdinal hit = cut + extra
    absolute = trans at (trans (cong (+ (actorBlockTransitionCount originalLeft + extra)) (r275OperationalLeftStart step leftIn))
      (trans (plusAssociative (transitionCount (traceBeforeBlock originalLeft) + actorBlockTransitionCount originalRight)
        (actorBlockTransitionCount originalLeft) extra)
        (cong (+ extra) (sym (r276TransposedExteriorCut originalLeft originalRight (safetyBlocksOrdered safety) (safetyBlocksAdjacent safety))))))

    0 origin : LocatedActionOccurrence request source
    origin = replayActionOrigin (finiteDerivationOccurrenceCorrespondence (wholeBlockFiniteDerivation (blockSwapWholeDerivation step))) hit

    0 fixed : locatedActionOrdinal origin = locatedActionOrdinal hit
    fixed = sym (r276WholeSuffixPreimage {reached = blockSwapFinal step} {target = blockSwapTrace step}
      (blockSwapWholeDerivation step) hit (replace {p = LTE cut} (sym absolute) (lteAddRight cut)))

    0 close : (local : R269LocalHit (prefixThroughBlock originalRight) (traceAfterBlock originalRight) origin) ->
      (local : R269LocalHit (prefixThroughBlock originalRight) (traceAfterBlock originalRight) origin **
        locatedActionOrdinal (localHit local) = extra)
    close local = (local ** addLeftInjective cut (locatedActionOrdinal (localHit local)) extra
      (trans (cong (+ locatedActionOrdinal (localHit local)) (sym (o19PrefixThroughCount originalRight)))
        (trans (sym (localPosition local)) (trans fixed absolute))))
