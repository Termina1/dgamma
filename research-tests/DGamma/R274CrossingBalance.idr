module DGamma.R274CrossingBalance

import Data.List
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R274AdjacentOrdinalFaithful
import DGamma.R274AdjacentTally
import DGamma.R274CountTouches
import DGamma.R274IncAt

%default total
%unbound_implicits off

||| Fold the authoritative crossing labels and the actual sealed map
||| together. The balance is about the final physical ordinal, not merely
||| the list of action values or the target actor order.
public export
0 r274CrossingBalance : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, currentEnd, targetEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {current : Transitions initial currentEnd} -> {target : Transitions initial targetEnd} ->
  {leftActor, rightActor : name} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftActor source} ->
  {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightActor source} ->
  {prefixMap : ActionRegistrationReplayCorrespondence name key world error value source current} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq current target} ->
  {positions : List (Nat, Nat)} ->
  DerivationCrossesBlockPositions name key world error value protocol nameEq keyEq source leftBlock rightBlock prefixMap chain positions ->
  (faithful : {a, b : Action name key value world error} ->
    (x : LocatedActionOccurrence a current) -> (y : LocatedActionOccurrence b current) ->
    ((locatedActionOrdinal (replayActionOrigin prefixMap x) = locatedActionOrdinal (replayActionOrigin prefixMap y) ->
      locatedActionOrdinal x = locatedActionOrdinal y),
     (locatedActionOrdinal x = locatedActionOrdinal y ->
      locatedActionOrdinal (replayActionOrigin prefixMap x) = locatedActionOrdinal (replayActionOrigin prefixMap y)))) ->
  {request : Action name key value world error} -> (hit : LocatedActionOccurrence request target) ->
  locatedActionOrdinal hit + r274CountTouches (transitionCount (traceBeforeBlock rightBlock)) snd
      (locatedActionOrdinal (replayActionOrigin prefixMap (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) hit))) positions =
  locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) hit) +
    r274CountTouches (transitionCount (traceBeforeBlock leftBlock)) fst
      (locatedActionOrdinal (replayActionOrigin prefixMap (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) hit))) positions
r274CrossingBalance BlockCrossingsDone faithful hit = Refl
r274CrossingBalance {leftBlock} {rightBlock} {request}
    (BlockCrossingsStep {leftPosition} {rightPosition} _ front _ _ _ _ _ seal _ rest prefixMap leftLabel rightLabel pairs next) faithful hit =
  count (replayActionOrigin (finiteDerivationOccurrenceCorrespondence rest) hit)
    (r274CrossingBalance next (\x, y => extend x y
      (r274AdjacentOrdinalFaithful seal x y)
      (faithful (replayActionOrigin (swappedOccurrenceCorrespondence seal) x)
                (replayActionOrigin (swappedOccurrenceCorrespondence seal) y))) hit)
  where
    0 extend : {a, b : Action name key value world error} ->
      (x : LocatedActionOccurrence a (swappedTrace seal)) -> (y : LocatedActionOccurrence b (swappedTrace seal)) ->
      ((locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence seal) x) =
          locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence seal) y) -> locatedActionOrdinal x = locatedActionOrdinal y),
       (locatedActionOrdinal x = locatedActionOrdinal y -> locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence seal) x) =
          locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence seal) y))) ->
      ((locatedActionOrdinal (replayActionOrigin prefixMap (replayActionOrigin (swappedOccurrenceCorrespondence seal) x)) =
          locatedActionOrdinal (replayActionOrigin prefixMap (replayActionOrigin (swappedOccurrenceCorrespondence seal) y)) ->
          locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence seal) x) =
          locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence seal) y)),
       (locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence seal) x) =
          locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence seal) y) ->
          locatedActionOrdinal (replayActionOrigin prefixMap (replayActionOrigin (swappedOccurrenceCorrespondence seal) x)) =
          locatedActionOrdinal (replayActionOrigin prefixMap (replayActionOrigin (swappedOccurrenceCorrespondence seal) y)))) ->
      ((locatedActionOrdinal (replayActionOrigin prefixMap (replayActionOrigin (swappedOccurrenceCorrespondence seal) x)) =
          locatedActionOrdinal (replayActionOrigin prefixMap (replayActionOrigin (swappedOccurrenceCorrespondence seal) y)) ->
          locatedActionOrdinal x = locatedActionOrdinal y),
       (locatedActionOrdinal x = locatedActionOrdinal y ->
          locatedActionOrdinal (replayActionOrigin prefixMap (replayActionOrigin (swappedOccurrenceCorrespondence seal) x)) =
          locatedActionOrdinal (replayActionOrigin prefixMap (replayActionOrigin (swappedOccurrenceCorrespondence seal) y))))
    extend x y (pullInjective, pullCongruent) (prefixInjective, prefixCongruent) =
      (\same => pullInjective (prefixInjective same), \same => prefixCongruent (pullCongruent same))

    0 baseL : Nat
    baseL = transitionCount (traceBeforeBlock leftBlock)

    0 baseR : Nat
    baseR = transitionCount (traceBeforeBlock rightBlock)

    0 sourceAt : LocatedActionOccurrence request (swappedTrace seal) -> Nat
    sourceAt image = locatedActionOrdinal (replayActionOrigin prefixMap (replayActionOrigin (swappedOccurrenceCorrespondence seal) image))

    0 count : (image : LocatedActionOccurrence request (swappedTrace seal)) ->
      locatedActionOrdinal hit + r274CountTouches baseR snd (sourceAt image) pairs =
      locatedActionOrdinal image + r274CountTouches baseL fst (sourceAt image) pairs ->
      locatedActionOrdinal hit + r274CountTouches baseR snd (sourceAt image) ((leftPosition, rightPosition) :: pairs) =
      locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence seal) image) +
        r274CountTouches baseL fst (sourceAt image) ((leftPosition, rightPosition) :: pairs)
    count image balance = r274AdjacentTally (locatedActionOrdinal hit)
      (r274CountTouches baseL fst (sourceAt image) pairs) (r274CountTouches baseR snd (sourceAt image) pairs)
      (sourceAt image) (baseL + leftPosition) (baseR + rightPosition) (operationalOrdinalRelation (swappedOccurrenceFold seal) image)
      (\equal => trans (fst (faithful (replayActionOrigin (swappedOccurrenceCorrespondence seal) image) (currentNodeOccurrence leftLabel))
        (trans equal (sym (sourceNodeIsExactBlockPosition leftLabel)))) (currentNodeIsExactOccurrence leftLabel))
      (\equal => trans (snd (faithful (replayActionOrigin (swappedOccurrenceCorrespondence seal) image) (currentNodeOccurrence leftLabel))
        (trans equal (sym (currentNodeIsExactOccurrence leftLabel)))) (sourceNodeIsExactBlockPosition leftLabel))
      (\equal => trans (fst (faithful (replayActionOrigin (swappedOccurrenceCorrespondence seal) image) (currentNodeOccurrence rightLabel))
        (trans equal (sym (sourceNodeIsExactBlockPosition rightLabel)))) (currentNodeIsExactOccurrence rightLabel))
      (\equal => trans (snd (faithful (replayActionOrigin (swappedOccurrenceCorrespondence seal) image) (currentNodeOccurrence rightLabel))
        (trans equal (sym (currentNodeIsExactOccurrence rightLabel)))) (sourceNodeIsExactBlockPosition rightLabel)) balance
