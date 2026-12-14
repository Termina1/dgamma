module DGamma.R246OperationalFinite

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19SurfaceSpike
import Decidable.Equality

%default total
%unbound_implicits off

||| Forget the actor-order indices of an already executed permutation, not
||| its seals or tape cuts. This is a migration consumer, not a selector from
||| a pure permutation certificate.
public export
0 r246OperationalFinite :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {sourceOrder, targetOrder : List name} -> {certificate : CertifiedActorPermutation name sourceOrder targetOrder} ->
  {initial, sourceEnd, targetEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source} ->
  {premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source} ->
  OperationalActorPermutation name key world error value protocol nameEq keyEq certificate source blocks premises target ->
  FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target
r246OperationalFinite (OperationalActorDone _ _) = FiniteAdjacentSwapDone
r246OperationalFinite (OperationalActorStep _ _ _ _ _ step rest) =
  o19AppendFinite (wholeBlockFiniteDerivation (blockSwapWholeDerivation step)) (r246OperationalFinite rest)
