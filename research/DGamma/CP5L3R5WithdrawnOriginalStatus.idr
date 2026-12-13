module DGamma.CP5L3R5WithdrawnOriginalStatus

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5L3R1InertEndpoint
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Get retirement, clean inactivity and empty ordered bindings from the
||| actual canonical withdrawal and the observed original fiber's lookup.
export
0 l3r5WithdrawnOriginalStatus :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {protocol : RegistrationProtocol key value world error} ->
  {initial, finalState : SystemState name key value world error} ->
  {trace : Transitions initial finalState} ->
  (capital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq trace) ->
  (actor : name) ->
  (0 withdrawn : Elem actor (endpointWithdrawnNames (canonicalEndpoint (canonicalSchedule capital)))) ->
  (fiber : Fiber name key value world error) ->
  (0 found : lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor
    (registry finalState) = Just fiber) ->
  (retired fiber = True, fiberLifecycle fiber = Inactive Nothing,
    bindings (ownedValues (fiberTable fiber)) = [])
l3r5WithdrawnOriginalStatus {name} {key} {world} {error} {value} nameEq keyEq {finalState}
  capital actor withdrawn fiber found =
    case endpointNamesWithdrawn (canonicalEndpoint (canonicalSchedule capital)) actor withdrawn of
      NameAlreadyAbsent absent _ => case trans (sym absent) found of Refl impossible
      VestigialNameWithdrawn actual readback retiredTrue notInstalled empty _ =>
        case trans (sym readback) found of
          Refl => (retiredTrue,
            l3r1WithdrawnFiberCleanInactive nameEq finalState
              (replayNoFailure (chainReplayCapital (capitalPremises capital))) actor actual readback notInstalled,
            empty)
