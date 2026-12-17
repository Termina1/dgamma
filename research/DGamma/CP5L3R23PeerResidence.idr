module DGamma.CP5L3R23PeerResidence

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22RetainedCut
import DGamma.CP5L3R23FirstStampedRemove
import Decidable.Equality

%default total
%unbound_implicits off

||| The retained descriptor is historical. Its exact stamp is either still
||| resident in the actual final registry or has a first post-birth removal.
||| A new generation at the same raw name does not witness the first arm.
public export
L3R23PeerResidence :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) ->
  {initial, finalState : SystemState name key value world error} ->
  {whole : Transitions initial finalState} ->
  {event : RegistrationEvent name key world error value} ->
  (finalIndex : RegistrationIndexState name) -> L3R22RetainedCut nameEq whole event -> Type
L3R23PeerResidence {name} {key} {world} {error} {value} {finalState} {event} nameEq finalIndex cut =
  Either
    ( lookupCurrentGeneration @{nameEq} (eventChild event) (indexedLiveGenerations finalIndex) =
        Just (eventChildGeneration event),
      (cell : Fiber name key value world error **
        lookupFiber @{nameEq} {name} {key} {value} {world} {error} (eventChild event) (registry finalState) = Just cell) )
    (L3R23FirstStampedRemove nameEq (eventChild event) (eventChildGeneration event)
      (S (birthOrdinal cut))
      (advanceGenerationEnvironment @{nameEq} (birthOrdinal cut) (transitionAction (birthEdge cut))
        (indexedLiveGenerations (birthIndex cut))) (postBirthTape cut))
