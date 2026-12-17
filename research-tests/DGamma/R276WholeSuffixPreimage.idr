module DGamma.R276WholeSuffixPreimage

import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianLengthSpike
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.CP5O19SanctionedOpeningGuardSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R246TypedForwardReadback
import DGamma.R259FiniteOriginOrdinal
import DGamma.R276WholeAfterRightFixed

%default total
%unbound_implicits off

||| Converse on the same sealed map: a native target cell beyond the two
||| transported widths has its origin at the identical source ordinal.
||| Choose the actual source cell there; do not identify repeated labels.
public export
0 r276WholeSuffixPreimage : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {sourceOrder, targetOrder : List name} -> {swap : AdjacentActorOrderSwap name sourceOrder targetOrder} ->
  {initial, final, reached : SystemState name key value world error} ->
  {source : Transitions initial final} -> {target : Transitions initial reached} ->
  {blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source} ->
  {premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source} ->
  {safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises} ->
  (whole : WholeBlockSwapDerivation name key world error value protocol nameEq keyEq swap source blocks premises safety target) ->
  {request : Action name key value world error} -> (hit : LocatedActionOccurrence request target) ->
  LTE (transitionCount (traceBeforeBlock (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) +
       actorBlockTransitionCount (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)))
      (locatedActionOrdinal hit) ->
  locatedActionOrdinal hit =
    locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (wholeBlockFiniteDerivation whole)) hit)
r276WholeSuffixPreimage {swap} {blocks} {safety} {source} {target} whole hit beyond =
  case o19SelectOrdinal source (locatedActionOrdinal hit)
    (replace {p = LT (locatedActionOrdinal hit)} (o19FiniteTraceCount chain) (o19LocatedOrdinalBound hit)) of
      MkO19OccurrenceAt _ chosen at => case r246TypedForwardReadback chain chosen of
        (image ** (reads, _, _)) =>
          sym (trans (r259FiniteOriginOrdinal chain hit image
            (sym (trans (r276WholeAfterRightFixed whole image (replace {p = LTE cut}
              (sym (trans reads at)) beyond)) (trans reads at)))) (trans reads at))
  where
    0 chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target
    chain = wholeBlockFiniteDerivation whole

    0 cut : Nat
    cut = transitionCount (traceBeforeBlock (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) +
      actorBlockTransitionCount (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))
