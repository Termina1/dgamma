module DGamma.CP5L3R23CurrentNativeBirth

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R23NativeGenerationProjection
import DGamma.CP5O20GlobalActivationHistorySpike
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow a final lookup in the accepted native index to its stamped birth
||| on that very original tape. The selected raw name can have earlier births.
public export
0 l3r23CurrentNativeBirth :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, finalState : SystemState name key value world error} ->
  {nameEq : DecEq name} -> {finalIndex : RegistrationIndexState name} ->
  {tape : Transitions initial finalState} ->
  {events : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan nameEq Z emptyRegistrationIndex tape finalIndex events ->
  (child : name) -> (stamp : RegistrationGeneration name) ->
  lookupCurrentGeneration @{nameEq} child (indexedLiveGenerations finalIndex) = Just stamp ->
  CurrentGenerationBirth name key world error value tape child stamp
l3r23CurrentNativeBirth {name} {key} {world} {error} {value} {nameEq} {finalIndex} {tape} scan child stamp found =
  case l3r23NativeGenerationProjection scan of
    (last ** indexed) => currentBirthFromGenerationScan name key world error value nameEq
      tape last (indexedLiveGenerations finalIndex) indexed child stamp found
