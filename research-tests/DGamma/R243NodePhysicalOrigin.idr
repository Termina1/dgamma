module DGamma.R243NodePhysicalOrigin

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.CP5O19OrdinalPlanSpike
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Relate an actual target occurrence to its physical source index using
||| the node's sealed ordinal relation. The expected transposition is
||| selected by the coordinate alone, even for repeated equal labels.
public export
0 r243NodePhysicalOrigin :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, before, middle, afterState, originalEnd : SystemState name key value world error} ->
  {source : Transitions initial originalEnd} ->
  {front : Transitions initial before} -> {left : Transition before middle} ->
  {right : Transition middle afterState} -> {tail : Transitions afterState originalEnd} ->
  {diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right} ->
  (node : AdjacentSwapResult name key world error value protocol nameEq keyEq source front left right tail diamond) ->
  {action : Action name key value world error} ->
  (location : LocatedActionOccurrence action (swappedTrace node)) ->
  (targetIndex, sourceIndex : Nat) -> locatedActionOrdinal location = targetIndex ->
  AdjacentSwapOrdinalRelation (transitionCount front) targetIndex sourceIndex ->
  locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence node) location) = sourceIndex
r243NodePhysicalOrigin {front} node location targetIndex sourceIndex exact expected =
  trans (o19AdjacentSourceOrdinalExact (transitionCount front) (locatedActionOrdinal location)
    (locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence node) location))
    (operationalOrdinalRelation (swappedOccurrenceFold node) location))
    (trans (cong (\position => DPair.fst (adjacentSwapOrdinalExhaustive (transitionCount front) position)) exact)
      (sym (o19AdjacentSourceOrdinalExact (transitionCount front) targetIndex sourceIndex expected)))
