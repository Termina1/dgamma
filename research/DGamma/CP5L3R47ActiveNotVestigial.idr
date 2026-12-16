module DGamma.CP5L3R47ActiveNotVestigial

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| A present Active row is not a vestigial packet at that coordinate:
||| the packet's very same row would have to be cleanly Inactive.
public export
0 l3r47ActiveNotVestigial :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {current : GenerationEnvironment name} -> {discarded : List (RegistrationGeneration name)} ->
  {state : SystemState name key value world error} -> {actor : name} ->
  (cell : Fiber name key value world error) ->
  lookupFiber @{nameEq} actor (registry state) = Just cell ->
  isActive (fiberLifecycle cell) = True ->
  Not (VestigialEndpointGeneration name key world error value nameEq keyEq current discarded actor state)
l3r47ActiveNotVestigial {name} {key} {value} {world} {error} cell found active packet =
  clash (trans (sym active) (replace
    {p = \row : Fiber name key value world error => isActive (fiberLifecycle row) = False}
    (justInjective (trans (sym (vestigialFiberPresent packet)) found)) inactivePacket))
  where
    0 inactivePacket : isActive (fiberLifecycle (vestigialFiber packet)) = False
    inactivePacket = rewrite vestigialInactiveClean packet in Refl

    0 clash : True = False -> Void
    clash Refl impossible
