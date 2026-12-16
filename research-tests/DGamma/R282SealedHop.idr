module DGamma.R282SealedHop

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianSitePlanSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R281CarrySealedCursor
import DGamma.R282HopHistory

import DGamma.R281ReachedOASuccess

%default total
%unbound_implicits off

||| Read one node from an accepted R281 result and retape its singleton
||| derivation by the result's exact returned tape equation. This proves
||| the site, count and coordinate action of that node, not an equality
||| about a caller-constructed cursor's stored history field.
public export
0 r282SealedHop :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {rightOwner : name} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {prior : O19ReachedCursor name key world error value protocol nameEq keyEq source} ->
  {leftRequest, rightRequest : Action name key value world error} ->
  {left : LocatedActionOccurrence leftRequest (cursorTrace prior)} ->
  {right : LocatedActionOccurrence rightRequest (cursorTrace prior)} ->
  (step : R281ReachedOASuccess prior left right rightOwner) ->
  (hop : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq (cursorTrace prior) (cursorTrace (nextCursor step)) **
    (o19CrossingSites hop = [locatedActionOrdinal left], finiteAdjacentSwapNodeCount hop = 1,
     {action : Action name key value world error} -> (hit : LocatedActionOccurrence action (cursorTrace (nextCursor step))) ->
     AdjacentSwapOrdinalRelation (locatedActionOrdinal left) (locatedActionOrdinal hit)
       (locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence hop) hit))))
r282SealedHop {name} {key} {world} {error} {value} {protocol} {nameEq} {keyEq} {first} {prior} {left} {right} step =
  retape (sym (nextNodeExact step)) (sealData node)
  where
    0 alignedRight : Transition (actionAfterState left) (actionAfterState right)
    alignedRight = replace {p = \at => Transition at (actionAfterState right)} (sym (reachedJoint step)) (locatedTransition right)

    0 node : AdjacentSwapResult name key world error value protocol nameEq keyEq (cursorTrace prior)
      (beforeActionOccurrence left) (locatedTransition left) alignedRight (afterActionOccurrence right) (reachedDiamond step)
    node = reachedNode step

    0 HopAt : (end : SystemState name key value world error ** Transitions first end) -> Type
    HopAt cap = (hop : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq (cursorTrace prior) (DPair.snd cap) **
      (o19CrossingSites hop = [locatedActionOrdinal left], finiteAdjacentSwapNodeCount hop = 1,
       {action : Action name key value world error} -> (hit : LocatedActionOccurrence action (DPair.snd cap)) ->
       AdjacentSwapOrdinalRelation (locatedActionOrdinal left) (locatedActionOrdinal hit)
         (locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence hop) hit))))

    0 retape : {from, to : (end : SystemState name key value world error ** Transitions first end)} -> from = to -> HopAt from -> HopAt to
    retape Refl hop = hop

    0 sealData : (seal : AdjacentSwapResult name key world error value protocol nameEq keyEq (cursorTrace prior)
      (beforeActionOccurrence left) (locatedTransition left) alignedRight (afterActionOccurrence right) (reachedDiamond step)) ->
      HopAt (replayedFinal seal ** swappedTrace seal)
    sealData seal = (nonEmptyToFiniteAdjacentSwapDerivation
      (Builtin.snd (DPair.snd (r281CarrySealedCursor prior (beforeActionOccurrence left)
        (locatedTransition left) alignedRight (afterActionOccurrence right) (reachedDiamond step) seal))) **
      (Refl, Refl, \hit => operationalOrdinalRelation (swappedOccurrenceFold seal) hit))
