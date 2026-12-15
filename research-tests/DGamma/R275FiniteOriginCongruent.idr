module DGamma.R275FiniteOriginCongruent

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R274AdjacentOrdinalFaithful

%default total
%unbound_implicits off

||| The actual finite pullback respects equality of physical target
||| ordinals, also when the hits used to read that ordinal differ.
public export
0 r275FiniteOriginCongruent : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  {a, b : Action name key value world error} -> (first : LocatedActionOccurrence a target) ->
  (second : LocatedActionOccurrence b target) -> locatedActionOrdinal first = locatedActionOrdinal second ->
  locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) first) =
  locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) second)
r275FiniteOriginCongruent FiniteAdjacentSwapDone _ _ coincide = coincide
r275FiniteOriginCongruent (FiniteAdjacentSwapStep _ _ _ _ _ _ _ node _ rest) x y coincide =
  snd (r274AdjacentOrdinalFaithful node
    (replayActionOrigin (finiteDerivationOccurrenceCorrespondence rest) x)
    (replayActionOrigin (finiteDerivationOccurrenceCorrespondence rest) y))
    (r275FiniteOriginCongruent rest x y coincide)
