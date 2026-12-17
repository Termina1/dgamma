module DGamma.R259AppendedOrigin

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ReplayObservationSpike
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 r259AppendedOrigin : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, middleEnd, targetEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {mid : Transitions initial middleEnd} -> {target : Transitions initial targetEnd} ->
  (prior : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source mid) ->
  (later : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq mid target) ->
  {request : Action name key value world error} -> (hit : LocatedActionOccurrence request target) ->
  replayActionOrigin (finiteDerivationOccurrenceCorrespondence (o19AppendFinite prior later)) hit =
  replayActionOrigin (finiteDerivationOccurrenceCorrespondence prior)
    (replayActionOrigin (finiteDerivationOccurrenceCorrespondence later) hit)
r259AppendedOrigin FiniteAdjacentSwapDone later hit = Refl
r259AppendedOrigin (FiniteAdjacentSwapStep _ _ _ _ _ _ _ node _ rest) later hit =
  cong (replayActionOrigin (swappedOccurrenceCorrespondence node)) (r259AppendedOrigin rest later hit)
