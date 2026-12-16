module DGamma.R282CarryHopHistory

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

%default total
%unbound_implicits off

||| Read the singleton script, derivation extension and physical pullback
||| of the exact R281 carry, without copying a transition or any origin.
public export
0 r282CarryHopHistory :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, first, middle, last : SystemState name key value world error} ->
  {source : Transitions initial final} ->
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  (front : Transitions initial first) -> (left : Transition first middle) ->
  (right : Transition middle last) -> (tail : Transitions last (cursorFinal prior)) ->
  (diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right) ->
  (node : AdjacentSwapResult name key world error value protocol nameEq keyEq
    (cursorTrace prior) front left right tail diamond) ->
  R282HopHistory prior (DPair.fst (r281CarrySealedCursor prior front left right tail diamond node))
    (Builtin.snd (DPair.snd (r281CarrySealedCursor prior front left right tail diamond node))) (transitionCount front)
r282CarryHopHistory prior front left right tail diamond node =
  (Refl, Refl, Refl, \hit => operationalOrdinalRelation (swappedOccurrenceFold node) hit)
