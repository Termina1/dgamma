module DGamma.CP5OccurrenceSwapReplay

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.CP5OccurrenceSwapDiamond
import DGamma.CP5OccurrenceSwapExternal
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Realize an admissible occurrence crossing and replay its actual suffix.
||| The result already transports all replay fields, exact native observations,
||| external inputs, and the positional/generation correspondence. This does
||| not prescribe any canonical ordering of occurrences.
export
0 nativeOccurrenceReplay :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, first, middle, last, finalState : SystemState name key value world error} ->
  (source : Transitions initial finalState) -> (earlier : Transitions initial first) ->
  (left : Transition first middle) -> (right : Transition middle last) -> (later : Transitions last finalState) ->
  (decomposition : appendTransitions earlier (MoreTransitions left (MoreTransitions right later)) = source) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  (orientation : AdjacentSwapOrientationEvidence left right) -> OccurrenceLicensing orientation ->
  OccurrenceInputOrder nameEq left right ->
  Not (actionOwner (transitionAction left) = actionOwner (transitionAction right)) ->
  CheckedEarlyApplication name key world error value nameEq keyEq first (transitionAction right) (transitionTag right) ->
  (diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right **
    AdjacentSwapResult name key world error value protocol nameEq keyEq source earlier left right later diamond)
nativeOccurrenceReplay nameEq keyEq protocol source earlier left right later decomposition bundle orientation licenses inputs distinct early =
  seal (nativeOccurrenceDiamond nameEq keyEq protocol source earlier left right later decomposition bundle orientation licenses distinct early)
  where
    0 seal : (diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right) ->
      (same : LocalRelationalDiamond name key world error value nameEq keyEq left right **
        AdjacentSwapResult name key world error value protocol nameEq keyEq source earlier left right later same)
    seal diamond = (diamond ** adjacentSwapSuffixSpike nameEq keyEq protocol source earlier left right later decomposition bundle diamond
      (preserveOccurrenceExternal nameEq keyEq left right
        (fst (o19SourcePairFacts nameEq keyEq protocol source earlier left right later decomposition bundle)) distinct inputs diamond))
