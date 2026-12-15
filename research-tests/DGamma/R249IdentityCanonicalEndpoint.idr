module DGamma.R249IdentityCanonicalEndpoint

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Reflexive control/effect endpoint with both withdrawal domains empty.
public export
0 r249IdentityCanonicalEndpoint :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (state : SystemState name key value world error) ->
  CanonicalEndpointRelation name key world error value nameEq keyEq state state
r249IdentityCanonicalEndpoint {name} {key} {world} {error} {value} nameEq keyEq state =
  MkCanonicalEndpointRelation [] [] (effectStateReflexive keyEq (projectEffectState @{nameEq} state))
    (\actor, outside => fiberControlMaybeReflexive (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry state)))
    (\actor, member => absurd member) (\actor, member => absurd member)
