module DGamma.CP5L3R41StaticLookup

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Decidable.Equality

%default total
%unbound_implicits off

||| Exhaustive unary view of an actual original registry query. A present
||| non-vestigial row carries its exact original live stamp.
public export
record L3R41StaticLookup
  {name, key, world, error : Type} {value : key -> Type}
  (nameEq : DecEq name) (keyEq : DecEq key)
  (0 live : GenerationEnvironment name) (0 deleted : List (RegistrationGeneration name))
  (0 end : SystemState name key value world error) (0 actor : name) where
  constructor MkL3R41StaticLookup
  0 staticLookupCase : Either (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry end) = Nothing)
    (Either (VestigialEndpointGeneration name key world error value nameEq keyEq live deleted actor end)
      (stamp : RegistrationGeneration name ** cell : Fiber name key value world error **
        ( lookupCurrentGeneration @{nameEq} actor live = Just stamp,
          lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry end) = Just cell,
          Not (VestigialEndpointGeneration name key world error value nameEq keyEq live deleted actor end) )))
