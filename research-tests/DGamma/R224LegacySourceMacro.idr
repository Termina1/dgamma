module DGamma.R224LegacySourceMacro

import DGamma.CP3
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.Core
import DGamma.Coeffects
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19OperationalAssemblySpike
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.R222MacroOccurrence
import DGamma.R222MacroEndpoint
import DGamma.R224LegacyCoordinates
import DGamma.R224LegacyPhysical
import DGamma.R224LegacyEndpoint
import DGamma.R224LegacySyntax
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Convert the old producer's exact step, retaining its physical
||| nonempty chain, its endpoint and its separate literal input relation.
export
0 legacyStepBoundary :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> {protocol : RegistrationProtocol key value world error} ->
  {sourceOrder, targetOrder : List name} -> {swap : AdjacentActorOrderSwap name sourceOrder targetOrder} ->
  {first, end : SystemState name key value world error} -> {source : Transitions first end} ->
  {blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source} ->
  {premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source} ->
  {safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises} ->
  (step : OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks premises safety) ->
  MacroBoundaryKernel name key world error value nameEq keyEq identityNameBijection
    (legacyChainCoordinates (wholeBlockFiniteDerivation (blockSwapWholeDerivation step))) source (blockSwapTrace step)
legacyStepBoundary nameEq keyEq step = MkMacroBoundaryKernel
  (legacyChainTransport (wholeBlockFiniteDerivation (blockSwapWholeDerivation step)))
  (blockSwapSameExternalInputs step)
  (legacyIdentityEndpoint nameEq keyEq (blockSwapEndpoint step))
