module DGamma.CP5L3R25SameStampSameActor

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R23NativeGenerationProjection
import DGamma.CP5L3R24EmptyScanStampOwner
import DGamma.CP5O20GlobalActivationHistorySpike
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the actual scan, not injectivity of the raw renaming: the name
||| carried by a live stamp agrees with each key at which it was read.
public export
0 l3r25SameStampSameActor :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {first, end : SystemState name key value world error} ->
  {whole : Transitions first end} -> {endIndex : RegistrationIndexState name} ->
  {events : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan nameEq Z emptyRegistrationIndex whole endIndex events ->
  (actor, peer : name) -> (stampA, stampB : RegistrationGeneration name) ->
  lookupCurrentGeneration @{nameEq} actor (indexedLiveGenerations endIndex) = Just stampA ->
  lookupCurrentGeneration @{nameEq} peer (indexedLiveGenerations endIndex) = Just stampB ->
  stampA = stampB -> actor = peer
l3r25SameStampSameActor scan actor peer stampA stampB foundA foundB same =
  case l3r23NativeGenerationProjection scan of
    (_ ** native) => trans (sym (l3r24EmptyScanStampOwner native actor stampA foundA))
      (trans (cong generationName same) (l3r24EmptyScanStampOwner native peer stampB foundB))
