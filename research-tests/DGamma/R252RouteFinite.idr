module DGamma.R252RouteFinite

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R246OperationalFinite
import DGamma.R252RouteOutput
import Decidable.Equality

%default total
%unbound_implicits off

||| Forget the ordering words, preserving the exact finite crossings and
||| the reached tape of this interpreter output.
public export
0 r252RouteFinite :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {before, after : List name} -> {initial, final : SystemState name key value world error} ->
  {source : Transitions initial final} ->
  {blocks : ActorBlockDecomposition name key world error value nameEq keyEq before source} ->
  {premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source} ->
  (output : R252RouteOutput name key world error value protocol nameEq keyEq before after source blocks premises) ->
  FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source (routeTrace output)
r252RouteFinite output = r246OperationalFinite (routeRealized output)
