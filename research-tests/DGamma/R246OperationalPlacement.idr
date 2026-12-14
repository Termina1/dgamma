module DGamma.R246OperationalPlacement

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R245CanonicalPlacementAfterFinite
import DGamma.R246OperationalFinite
import Decidable.Equality

%default total
%unbound_implicits off

||| Rebase the production placement actually consumed upstream of
||| CrossTrace, directly from a supplied realized operational permutation.
||| The canonical placement target and its support order do not change.
public export
0 r246OperationalPlacement :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {sourceOrder, targetOrder : List name} -> {certificate : CertifiedActorPermutation name sourceOrder targetOrder} ->
  {initial, sourceEnd, reachedEnd, canonicalEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {reached : Transitions initial reachedEnd} ->
  {canonical : Transitions initial canonicalEnd} -> {support : SystemState name key value world error} -> {order : List name} ->
  {blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source} ->
  {premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source} ->
  OperationalActorPermutation name key world error value protocol nameEq keyEq certificate source blocks premises reached ->
  CanonicalInputPlacement name key world error value nameEq keyEq support order reached canonical ->
  CanonicalInputPlacement name key world error value nameEq keyEq support order source canonical
r246OperationalPlacement protocol nameEq keyEq operational placement =
  r245CanonicalPlacementAfterFinite protocol nameEq keyEq (r246OperationalFinite operational) placement
