module DGamma.CP5L3R4ChildExcludesVestigial

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Decidable.Equality

%default total
%unbound_implicits off

||| Only the vestigial alternative is impossible for this particular row
||| shape. The actual child does not refute ordinary renamed controls.
export
0 l3r4ChildExcludesVestigial :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {currents : GenerationEnvironment name} -> {deleted : List (RegistrationGeneration name)} ->
  {state : SystemState name key value world error} ->
  (actor, child : name) -> (fiber : Fiber name key value world error) ->
  (0 found : lookupFiber {name} {key} {value} {world} {error} @{nameEq} child (registry state) = Just fiber) ->
  (0 owned : fiberParent fiber = ChildOf actor) ->
  VestigialEndpointGeneration name key world error value nameEq keyEq currents deleted actor state -> Void
l3r4ChildExcludesVestigial {name} {key} {world} {error} {value} nameEq keyEq {state} actor child fiber found owned impossiblePacket =
  noChildLookupParentDistinct {name} {key} {value} {world} {error} nameEq actor child fiber (registry state)
    (vestigialHasNoChild impossiblePacket) found owned
