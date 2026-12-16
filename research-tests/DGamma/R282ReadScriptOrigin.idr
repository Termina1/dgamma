module DGamma.R282ReadScriptOrigin

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianSitePlanSpike
import DGamma.CP5O19OrdinalPlanSpike
import DGamma.R282PullSiteOrdinals

%default total
%unbound_implicits off

||| Every physical occurrence in a sealed script pulls back by the exact
||| measured site transpositions; no injectivity of action values is used.
public export
0 r282ReadScriptOrigin :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {first, sourceLast, targetLast : SystemState name key value world error} ->
  {source : Transitions first sourceLast} -> {target : Transitions first targetLast} ->
  (trace : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  {action : Action name key value world error} -> (hit : LocatedActionOccurrence action target) ->
  locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence trace) hit) =
    r282PullSiteOrdinals (o19CrossingSites trace) (locatedActionOrdinal hit)
r282ReadScriptOrigin FiniteAdjacentSwapDone _ = Refl
r282ReadScriptOrigin (FiniteAdjacentSwapStep _ front _ _ _ _ _ seal _ rest) hit =
  trans (o19AdjacentSourceOrdinalExact (transitionCount front) (locatedActionOrdinal middleHit)
    (locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence seal) middleHit))
    (operationalOrdinalRelation (swappedOccurrenceFold seal) middleHit))
    (cong (\at => DPair.fst (adjacentSwapOrdinalExhaustive (transitionCount front) at)) (r282ReadScriptOrigin rest hit))
  where
    0 middleHit : LocatedActionOccurrence action (swappedTrace seal)
    middleHit = replayActionOrigin (finiteDerivationOccurrenceCorrespondence rest) hit
