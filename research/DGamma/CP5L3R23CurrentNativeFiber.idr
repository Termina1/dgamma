module DGamma.CP5L3R23CurrentNativeFiber

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R23NativeGenerationProjection
import DGamma.CP5O20GlobalActivationHistorySpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Reflect a final lookup of one exact generation to its actual registry cell.
||| No equality between the two histories' cells is inferred from this read.
public export
0 l3r23CurrentNativeFiber :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, finalState : SystemState name key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {finalIndex : RegistrationIndexState name} ->
  {tape : Transitions initial finalState} ->
  {events : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan nameEq Z emptyRegistrationIndex tape finalIndex events ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  (child : name) -> (stamp : RegistrationGeneration name) ->
  lookupCurrentGeneration @{nameEq} child (indexedLiveGenerations finalIndex) = Just stamp ->
  (cell : Fiber name key value world error **
    lookupFiber @{nameEq} {name} {key} {value} {world} {error} child (registry finalState) = Just cell)
l3r23CurrentNativeFiber {name} {key} {world} {error} {value} {nameEq} {keyEq} {finalIndex} {tape}
  scan aligned child stamp found = case l3r23NativeGenerationProjection scan of
    (last ** indexed) => currentFiberFromEmptyScan name key world error value nameEq keyEq
      tape last (indexedLiveGenerations finalIndex) indexed aligned child stamp found
