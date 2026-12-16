module DGamma.CP5L3R2FirstSelectedPacket

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5L3R1FirstDeletionChildless
import DGamma.CP5L3R1InertEndpoint
import DGamma.CP5L3R2OriginalFirstSelection
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Form one complete packet on the ORIGINAL endpoint. The accepted current
||| and discard observations may come from either side's authenticated scan.
||| Health/support come from the original row and original trace capital;
||| childlessness is derived from actual first-selection membership.
export
0 l3r2FirstSelectedOriginalPacket :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, finalState : SystemState name key value world error} ->
  (original : Transitions initial finalState) ->
  (capital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq original) ->
  (0 unique : UniqueRawNameInsertions name key world error value nameEq keyEq original) ->
  (actor : name) ->
  (0 withdrawn : Elem actor (endpointWithdrawnNames (canonicalEndpoint (canonicalSchedule capital)))) ->
  (0 first : (birth : Nat) -> Elem (MkRegistrationGeneration actor birth)
    (endpointWithdrawnGenerations (canonicalEndpoint (canonicalSchedule capital))) ->
    Elem (MkRegistrationGeneration actor birth)
      (l3r1FirstDeletionGenerations (reductionDeletionDerivation (capitalReduction capital)))) ->
  (fiber : Fiber name key value world error) ->
  (0 found : lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error}
    @{nameEq} actor (registry finalState) = Just fiber) ->
  (0 retiredTrue : retired fiber = True) -> (0 notInstalled : installed (fiberLifecycle fiber) = False) ->
  (0 empty : bindings (ownedValues (fiberTable fiber)) = []) ->
  {currents : GenerationEnvironment name} -> {deleted : List (RegistrationGeneration name)} ->
  (generation : RegistrationGeneration name) ->
  (0 current : lookupCurrentGeneration @{nameEq} actor currents = Just generation) ->
  (0 discarded : Elem generation deleted) ->
  VestigialEndpointGeneration name key world error value nameEq keyEq currents deleted actor finalState
l3r2FirstSelectedOriginalPacket {name} {key} {world} {error} {value} nameEq keyEq protocol {finalState} original capital unique actor withdrawn first
  fiber found retiredTrue notInstalled empty generation current discarded =
    case endpointNameHasWithdrawnGeneration (canonicalEndpoint (canonicalSchedule capital)) actor withdrawn of
      (birth ** chosen) => MkVestigialEndpointGeneration generation current discarded fiber found retiredTrue
        (l3r1WithdrawnFiberCleanInactive nameEq finalState (replayNoFailure (chainReplayCapital (capitalPremises capital)))
          actor fiber found notInstalled) empty
        (l3r2FirstSelectedWithdrawalChildless nameEq keyEq protocol original capital unique actor birth chosen
          (first birth chosen) fiber found)
        (l3r1WithdrawnFiberUnsupported name key world error value nameEq keyEq finalState actor fiber found retiredTrue)
