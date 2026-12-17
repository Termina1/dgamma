module DGamma.R282HopHistory

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianSitePlanSpike
import DGamma.CP5O19ReplayObservationSpike

%default total
%unbound_implicits off

||| One actual hop in cursor history, with its one-element physical script
||| and its exact ordinal pullback. This is stronger than endpoint equality.
public export
0 R282HopHistory :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  (prior, next : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  (hop : NonEmptyFiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq (cursorTrace prior) (cursorTrace next)) ->
  (point : Nat) -> Type
R282HopHistory {name} {key} {world} {error} {value} prior next hop point =
  (cursorDerivation next = o19AppendFinite (cursorDerivation prior) (nonEmptyToFiniteAdjacentSwapDerivation hop),
   o19CrossingSites (nonEmptyToFiniteAdjacentSwapDerivation hop) = [point],
   finiteAdjacentSwapNodeCount (nonEmptyToFiniteAdjacentSwapDerivation hop) = 1,
   {action : Action name key value world error} -> (hit : LocatedActionOccurrence action (cursorTrace next)) ->
   AdjacentSwapOrdinalRelation point (locatedActionOrdinal hit)
     (locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (nonEmptyToFiniteAdjacentSwapDerivation hop)) hit)))
