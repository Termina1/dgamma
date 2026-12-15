module DGamma.CP5L3R27RejectChildfulVestigial

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Decidable.Equality

%default total
%unbound_implicits off

||| A final checked child of this raw parent rules out the full vestigial
||| packet, even when the parent's own current birth was discarded.
public export
0 l3r27RejectChildfulVestigial :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {live : GenerationEnvironment name} -> {discarded : List (RegistrationGeneration name)} ->
  {finalState : SystemState name key value world error} -> {actor : name} ->
  (child : name) -> (childCell : Fiber name key value world error) ->
  lookupFiber @{nameEq} child (registry finalState) = Just childCell ->
  fiberParent childCell = ChildOf actor ->
  Not (VestigialEndpointGeneration name key world error value nameEq keyEq live discarded actor finalState)
l3r27RejectChildfulVestigial {nameEq} {finalState} {actor} child childCell found owned vestigial =
  noChildLookupParentDistinct nameEq actor child childCell (registry finalState)
    (vestigialHasNoChild vestigial) found owned
