module DGamma.R245CanonicalPlacementAfterFinite

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5O19OperationalAssemblySpike
import Decidable.Equality

%default total
%unbound_implicits off

||| Rebase the full production input-placement witness across actual finite
||| replay. The external occurrence relation changes its source; all root
||| and child birth proofs stay on the original placement's exact canonical
||| tape and support order. This neither constructs nor selects a schedule.
public export
0 r245CanonicalPlacementAfterFinite :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, sourceEnd, reachedEnd, canonicalEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {reached : Transitions initial reachedEnd} ->
  {canonical : Transitions initial canonicalEnd} -> {support : SystemState name key value world error} -> {order : List name} ->
  FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source reached ->
  CanonicalInputPlacement name key world error value nameEq keyEq support order reached canonical ->
  CanonicalInputPlacement name key world error value nameEq keyEq support order source canonical
r245CanonicalPlacementAfterFinite protocol nameEq keyEq chain placement = MkCanonicalInputPlacement
  (sameExternalOrchestrationTransitiveSpike nameEq (o19FiniteSameExternalInputs nameEq chain) (placementExternalInputsSame placement))
  (rootGenerationEarliestAvailable placement) (rootGenerationFresh placement) (rootGenerationBeforeOwnLifecycle placement)
  (childGenerationBeforeOwnLifecycle placement)
