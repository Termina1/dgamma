module DGamma.R274AdjacentOrdinalFaithful

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19OrdinalPlanSpike
import DGamma.CP5UniqueRawNameOrdinalCapital

%default total
%unbound_implicits off

||| Equality of original coordinates is reflected and preserved at one
||| sealed native node, even for differently typed action occurrences.
public export
0 r274AdjacentOrdinalFaithful : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, first, middle, last, sourceEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {front : Transitions initial first} ->
  {left : Transition first middle} -> {right : Transition middle last} -> {rest : Transitions last sourceEnd} ->
  {diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right} ->
  (seal : AdjacentSwapResult name key world error value protocol nameEq keyEq source front left right rest diamond) ->
  {a, b : Action name key value world error} ->
  (x : LocatedActionOccurrence a (swappedTrace seal)) -> (y : LocatedActionOccurrence b (swappedTrace seal)) ->
  ((locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence seal) x) =
    locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence seal) y) ->
    locatedActionOrdinal x = locatedActionOrdinal y),
   (locatedActionOrdinal x = locatedActionOrdinal y ->
    locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence seal) x) =
    locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence seal) y)))
r274AdjacentOrdinalFaithful {front} seal x y =
  (uniqueAdjacentOrdinalInjective (transitionCount front) (locatedActionOrdinal x) (locatedActionOrdinal y)
    (locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence seal) x))
    (locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence seal) y))
    (operationalOrdinalRelation (swappedOccurrenceFold seal) x) (operationalOrdinalRelation (swappedOccurrenceFold seal) y),
   \same => trans (o19AdjacentSourceOrdinalExact (transitionCount front) (locatedActionOrdinal x) _
      (operationalOrdinalRelation (swappedOccurrenceFold seal) x))
     (trans (cong (\at => DPair.fst (adjacentSwapOrdinalExhaustive (transitionCount front) at)) same)
       (sym (o19AdjacentSourceOrdinalExact (transitionCount front) (locatedActionOrdinal y) _
         (operationalOrdinalRelation (swappedOccurrenceFold seal) y)))))
