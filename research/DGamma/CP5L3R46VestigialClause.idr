module DGamma.CP5L3R46VestigialClause

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R46RetiredClause
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the literal lookup and retirement fields of the certificate.
||| Its own isSupported bit says nothing about an arbitrary candidate.
public export
0 l3r46VestigialClause :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (candidate : name -> Bool) ->
  (state : SystemState name key value world error) -> (actor : name) ->
  {live : GenerationEnvironment name} -> {deleted : List (RegistrationGeneration name)} ->
  VestigialEndpointGeneration name key world error value nameEq keyEq live deleted actor state ->
  supportClause @{nameEq} @{keyEq} candidate actor state = False
l3r46VestigialClause nameEq keyEq candidate state actor inert =
  l3r46RetiredClause nameEq keyEq candidate state actor (vestigialFiber inert)
    (vestigialFiberPresent inert) (vestigialRetired inert)
