module DGamma.CP5L3R39BirthActivationStamp

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22IndexPrefix
import DGamma.CP5L3R22OpeningRows
import DGamma.CP5L3R22ParentOpening
import DGamma.CP5L3R22ScanOpeningRows
import DGamma.CP5RegistrationParentBirthSpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| The actual scanner prefix authenticates the activation's parent stamp
||| at this insertion cut, for either disposition of the child birth.
public export
0 l3r39BirthActivationStamp :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, current, end : SystemState name key value world error} ->
  {tape : Transitions initial end} -> {rest : Transitions current end} ->
  {site : Nat} -> {index : RegistrationIndexState name} ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  L3R22IndexPrefix nameEq tape rest site index ->
  (child, parent : name) -> (component : Component key value world error) ->
  (activation : RegistrationActivation name) ->
  eventParentActivation (registrationEventAt @{nameEq} site index child parent component) = Just activation ->
  lookupCurrentGeneration @{nameEq} parent (indexedLiveGenerations index) = Just (activationParentGeneration activation)
l3r39BirthActivationStamp {name} {nameEq} {index = MkRegistrationIndexState live activations counts deleted}
    aligned priorIndex child parent component activation found =
  stampAtCut (authenticateOpeningRow (l3r22ScanOpeningRows aligned priorIndex) parent activation
    (parentActivationEntryFromLookup name nameEq parent activations activation found))
