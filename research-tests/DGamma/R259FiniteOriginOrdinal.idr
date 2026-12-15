module DGamma.R259FiniteOriginOrdinal

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.CP5O19OrdinalPlanSpike
import Decidable.Equality

%default total
%unbound_implicits off

||| Repeated payloads do not matter: each actual native seal determines
||| the predecessor ordinal by the same adjacent-position function.
public export
0 r259FiniteOriginOrdinal : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  {a, b : Action name key value world error} ->
  (one : LocatedActionOccurrence a target) -> (two : LocatedActionOccurrence b target) ->
  locatedActionOrdinal one = locatedActionOrdinal two ->
  locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) one) =
  locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) two)
r259FiniteOriginOrdinal FiniteAdjacentSwapDone one two same = same
r259FiniteOriginOrdinal (FiniteAdjacentSwapStep _ front _ _ _ _ _ step _ rest) one two same =
  trans (readOrigin (replayActionOrigin (finiteDerivationOccurrenceCorrespondence rest) one))
    (trans (cong (\n => DPair.fst (adjacentSwapOrdinalExhaustive (transitionCount front) n))
      (r259FiniteOriginOrdinal rest one two same))
      (sym (readOrigin (replayActionOrigin (finiteDerivationOccurrenceCorrespondence rest) two))))
  where
    0 readOrigin : {request : Action name key value world error} ->
      (hit : LocatedActionOccurrence request (swappedTrace step)) ->
      locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence step) hit) =
      DPair.fst (adjacentSwapOrdinalExhaustive (transitionCount front) (locatedActionOrdinal hit))
    readOrigin hit = o19AdjacentSourceOrdinalExact (transitionCount front) (locatedActionOrdinal hit)
      (locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence step) hit))
      (operationalOrdinalRelation (swappedOccurrenceFold step) hit)
