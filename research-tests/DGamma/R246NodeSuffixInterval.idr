module DGamma.R246NodeSuffixInterval

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R243NodePhysicalOrigin
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| An interval positioned entirely in the reached native suffix is also
||| an interval of the original tape. The position and tag are read through
||| the very same node seal, not a value search over repeated requests.
public export
0 r246NodeSuffixInterval :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, before, middle, afterState, end : SystemState name key value world error} ->
  {source : Transitions initial end} -> {front : Transitions initial before} ->
  {left : Transition before middle} -> {right : Transition middle afterState} ->
  {suffix : Transitions afterState end} -> {diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right} ->
  (node : AdjacentSwapResult name key world error value protocol nameEq keyEq source front left right suffix diamond) ->
  (low, high : Nat) -> LTE (S (S (transitionCount front))) low ->
  {action : Action name key value world error} -> (hit : LocatedActionOccurrence action (swappedTrace node)) ->
  LTE low (locatedActionOrdinal hit) -> LT (locatedActionOrdinal hit) high ->
  (locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence node) hit) = locatedActionOrdinal hit,
   LTE low (locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence node) hit)),
   LT (locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence node) hit)) high,
   transitionTag (locatedTransition (replayActionOrigin (swappedOccurrenceCorrespondence node) hit)) = transitionTag (locatedTransition hit))
r246NodeSuffixInterval {front} node low high strictlyAfter hit insideLow insideHigh =
  atOrigin (r243NodePhysicalOrigin node hit (locatedActionOrdinal hit) (locatedActionOrdinal hit) Refl
    (AdjacentSuffixOrdinal (transitive strictlyAfter insideLow)))
  where
    0 atOrigin : locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence node) hit) = locatedActionOrdinal hit ->
      (locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence node) hit) = locatedActionOrdinal hit,
       LTE low (locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence node) hit)),
       LT (locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence node) hit)) high,
       transitionTag (locatedTransition (replayActionOrigin (swappedOccurrenceCorrespondence node) hit)) = transitionTag (locatedTransition hit))
    atOrigin exact = (exact, replace {p = LTE low} (sym exact) insideLow,
      replace {p = \index => LT index high} (sym exact) insideHigh,
      replayActionTagPreserved (swappedOccurrenceCorrespondence node) hit)
