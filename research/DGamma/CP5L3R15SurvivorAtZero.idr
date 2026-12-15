module DGamma.CP5L3R15SurvivorAtZero

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5L3R14DeletionFoldOrdinalBound
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the source of the very occurrence selected by the full deletion fold.
||| No equality between the reduced tape and a separate projection is needed.
public export
0 l3r15SurvivorAtZero : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceFinal, targetFinal : SystemState name key value world error} ->
  {source : Transitions initial sourceFinal} -> {target : Transitions initial targetFinal} ->
  (derivation : ClosingFreeDeletionDerivation name key world error value protocol nameEq keyEq source target) ->
  {action : Action name key value world error} ->
  ((origin : LocatedActionOccurrence action source) -> locatedActionOrdinal origin = 0) ->
  (occurrence : LocatedActionOccurrence action target) -> locatedActionOrdinal occurrence = 0
l3r15SurvivorAtZero derivation sourceZero occurrence = onlyZero
  (replace {p = LTE (locatedActionOrdinal occurrence)}
    (sourceZero (replayActionOrigin (closingFreeDeletionOccurrenceFold derivation) occurrence))
    (l3r14DeletionFoldOrdinalBound derivation occurrence))
  where
    0 onlyZero : {n : Nat} -> LTE n 0 -> n = 0
    onlyZero LTEZero = Refl
