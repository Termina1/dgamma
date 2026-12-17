module DGamma.CP5L3R40VestigialScanTransfer

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R11NativeScanUnique
import DGamma.CP5L3R23NativeGenerationProjection
import DGamma.CP5L3R40QueriedDiscardAgreement
import DGamma.CP5O20GlobalActivationHistorySpike
import Decidable.Equality

%default total
%unbound_implicits off

||| The endpoint inertness fields stay at the same actual endpoint cell.
||| The current read is from unary scan agreement; discard transfer is
||| queried at exactly that current birth stamp, not at an older raw name.
public export
0 l3r40VestigialScanTransfer :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {first, finish : SystemState name key value world error} -> {tape : Transitions first finish} ->
  {endIn, endOut : RegistrationIndexState name} ->
  {eventsIn, eventsOut : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan nameEq Z emptyRegistrationIndex tape endIn eventsIn ->
  O20NativeActivationScan nameEq Z emptyRegistrationIndex tape endOut eventsOut ->
  (actor : name) ->
  VestigialEndpointGeneration name key world error value nameEq keyEq
    (indexedLiveGenerations endIn) (indexedDeletedGenerations endIn) actor finish ->
  VestigialEndpointGeneration name key world error value nameEq keyEq
    (indexedLiveGenerations endOut) (indexedDeletedGenerations endOut) actor finish
l3r40VestigialScanTransfer {nameEq} input output actor packet =
  case (l3r23NativeGenerationProjection input, l3r23NativeGenerationProjection output) of
    ((_ ** scanIn), (_ ** scanOut)) => case l3r11NativeScanUnique scanIn scanOut of
      (_, liveExact) => MkVestigialEndpointGeneration (vestigialGeneration packet)
        (trans (sym (cong (lookupCurrentGeneration @{nameEq} actor) liveExact)) (vestigialGenerationCurrent packet))
        (fst (l3r40QueriedDiscardAgreement (vestigialGeneration packet) input output) (vestigialBirthDiscarded packet))
        (vestigialFiber packet) (vestigialFiberPresent packet) (vestigialRetired packet)
        (vestigialInactiveClean packet) (vestigialInstalledKeysEmpty packet) (vestigialHasNoChild packet)
        (vestigialUnsupported packet)
