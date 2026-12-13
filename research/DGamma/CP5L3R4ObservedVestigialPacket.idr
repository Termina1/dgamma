module DGamma.CP5L3R4ObservedVestigialPacket

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5L3R1InertEndpoint
import DGamma.CP5L3R4ObservedChild
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| For a present original withdrawal with its real scanner readbacks, try
||| the exact CP3 packet. Health/table evidence comes from the actual original
||| withdrawal; inspect original children, not the canonical survivor. On
||| failure expose the actual child instead of asserting an unrestricted packet.
export
0 l3r4TryOriginalVestigialPacket :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {protocol : RegistrationProtocol key value world error} ->
  {initial, finalState : SystemState name key value world error} ->
  {trace : Transitions initial finalState} ->
  (capital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq trace) ->
  (actor : name) ->
  (0 withdrawn : Elem actor (endpointWithdrawnNames (canonicalEndpoint (canonicalSchedule capital)))) ->
  (fiber : Fiber name key value world error) ->
  (0 found : lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry finalState) = Just fiber) ->
  {currents : GenerationEnvironment name} -> {deleted : List (RegistrationGeneration name)} ->
  (generation : RegistrationGeneration name) ->
  (0 current : lookupCurrentGeneration @{nameEq} actor currents = Just generation) ->
  (0 discarded : Elem generation deleted) ->
  Either (VestigialEndpointGeneration name key world error value nameEq keyEq currents deleted actor finalState)
    (child : name ** childFiber : Fiber name key value world error **
      (lookupFiber {name} {key} {value} {world} {error} @{nameEq} child (registry finalState) = Just childFiber,
       fiberParent childFiber = ChildOf actor))
l3r4TryOriginalVestigialPacket {name} {key} {world} {error} {value} nameEq keyEq {finalState}
  capital actor withdrawn fiber found generation current discarded =
    case endpointNamesWithdrawn (canonicalEndpoint (canonicalSchedule capital)) actor withdrawn of
      NameAlreadyAbsent absent _ => case trans (sym absent) found of Refl impossible
      VestigialNameWithdrawn actual readback retiredTrue notInstalled empty absent =>
        case l3r4ReadOriginalChild nameEq actor (registry finalState) of
          Left childless => Left (MkVestigialEndpointGeneration generation current discarded actual readback retiredTrue
            (l3r1WithdrawnFiberCleanInactive nameEq finalState (replayNoFailure (chainReplayCapital (capitalPremises capital)))
              actor actual readback notInstalled) empty childless
            (l3r1WithdrawnFiberUnsupported name key world error value nameEq keyEq finalState actor actual readback retiredTrue))
          Right child => Right child
