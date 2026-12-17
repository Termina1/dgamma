module DGamma.CP5L3R32BirthLengthDemand

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R32BirthLengthAt
import Decidable.Equality

%default total
%unbound_implicits off

||| Demand at each actual current generated child which cannot be vestigial.
||| The source birth is returned, not an extra premise needed to query it.
public export
L3R32BirthLengthDemand :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {sourceFirst, sourceFinal, peerFirst, peerFinal : SystemState name key value world error} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (source : Transitions sourceFirst sourceFinal) ->
  (peer : Transitions peerFirst peerFinal) ->
  GenerationEnvironment name -> GenerationEnvironment name ->
  List (RegistrationGeneration name) -> (name -> name) -> Type
L3R32BirthLengthDemand {name} {key} {world} {error} {value} {sourceFinal}
    nameEq keyEq source peer sourceCurrent peerCurrent sourceDiscarded image =
  (child : name) -> (stamp : RegistrationGeneration name) ->
  lookupCurrentGeneration @{nameEq} child sourceCurrent = Just stamp ->
  (cell : Fiber name key value world error) ->
  lookupFiber @{nameEq} {key} {value} {world} {error} child (registry sourceFinal) = Just cell ->
  (parent : name) -> fiberParent cell = ChildOf parent ->
  Not (VestigialEndpointGeneration name key world error value nameEq keyEq
    sourceCurrent sourceDiscarded child sourceFinal) ->
  L3R32BirthLengthAt name key world error value nameEq source peer peerCurrent child (image child) stamp
