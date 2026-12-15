module DGamma.R259FollowFiniteOrigin

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.R259AppendedOrigin
import DGamma.R259FiniteOriginOrdinal
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 r259FollowFiniteOrigin : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, middleEnd, targetEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {mid : Transitions initial middleEnd} -> {target : Transitions initial targetEnd} ->
  (prior : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source mid) ->
  (later : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq mid target) ->
  {request : Action name key value world error} ->
  (old : LocatedActionOccurrence request mid) -> (new : LocatedActionOccurrence request target) ->
  {origin : Nat} -> locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence prior) old) = origin ->
  locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence later) new) = locatedActionOrdinal old ->
  locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (o19AppendFinite prior later)) new) = origin
r259FollowFiniteOrigin prior later old new original link =
  trans (cong locatedActionOrdinal (r259AppendedOrigin prior later new))
    (trans (r259FiniteOriginOrdinal prior (replayActionOrigin (finiteDerivationOccurrenceCorrespondence later) new) old link) original)
