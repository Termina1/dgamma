module DGamma.L2R33EndpointRelation

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R5Extensional
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Equality of a complete lookup preserves the exact ordered local service
||| binding table, including the common empty table for a missing name.
export
0 extensionalEffects : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  (left, right : SystemState name key value world error) ->
  (0 same : RegistryExtensional name key world error value ne left right) ->
  EffectStateRelated ke (projectEffectState @{ne} left) (projectEffectState @{ne} right)
extensionalEffects {name} {key} {world} {error} {value} ne ke left right same =
  MkEffectStateRelated (extensionalWorld same) (\selected => observe selected
    (lookupFiber {name} {key} {value} {world} {error} @{ne} selected (registry left)) Refl
    (sym (extensionalLookup same selected)))
  where
    0 observe : (selected : name) -> (observed : Maybe (Fiber name key value world error)) ->
      (0 foundLeft : lookupFiber {name} {key} {value} {world} {error} @{ne} selected (registry left) = observed) ->
      (0 foundRight : lookupFiber {name} {key} {value} {world} {error} @{ne} selected (registry right) = observed) ->
      bindings (effectTables (projectEffectState @{ne} left) selected) =
      bindings (effectTables (projectEffectState @{ne} right) selected)
    observe selected Nothing foundLeft foundRight = rewrite foundLeft in rewrite foundRight in Refl
    observe selected (Just fiber) foundLeft foundRight = rewrite foundLeft in rewrite foundRight in Refl

||| No omissions of either live names or historical generations. The latter
||| list is tied to a separate actual occurrence correspondence by the caller.
export
extensionalCanonicalEndpoint : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  (0 left, right : SystemState name key value world error) ->
  (0 same : RegistryExtensional name key world error value ne left right) ->
  CanonicalEndpointRelation name key world error value ne ke left right
extensionalCanonicalEndpoint {name} {key} {world} {error} {value} ne ke left right same =
  MkCanonicalEndpointRelation [] [] (extensionalEffects ne ke left right same)
    (\selected, outside => replace
      {p = FiberControlMaybeRelated (lookupFiber {name} {key} {value} {world} {error} @{ne} selected (registry left))}
      (extensionalLookup same selected) (fiberControlMaybeReflexive _))
    emptyNames emptyGenerations
  where
    0 emptyNames : RawNamesWithdrawn ne [] left right
    emptyNames name absent = absurd absent
    0 emptyGenerations : (n : name) -> Elem n [] -> (birth : Nat ** Elem (MkRegistrationGeneration n birth) [])
    emptyGenerations n absent = absurd absent

||| Compose only observations, never equality of whole registry records.
export
0 composeExtensionalEndpoints : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 left, middle, right : SystemState name key value world error} ->
  {ne : DecEq name} ->
  (0 first : RegistryExtensional name key world error value ne left middle) ->
  (0 next : RegistryExtensional name key world error value ne middle right) ->
  RegistryExtensional name key world error value ne left right
composeExtensionalEndpoints first next = MkRegistryExtensional
  (trans (extensionalWorld first) (extensionalWorld next))
  (\n => trans (extensionalLookup first n) (extensionalLookup next n))

||| The lists are observations of this exact producer, not postulated for
||| an arbitrary endpoint value.
export
0 extensionalWithdrawalLists : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (0 left, right : SystemState name key value world error) ->
  (0 same : RegistryExtensional name key world error value ne left right) ->
  (endpointWithdrawnNames (extensionalCanonicalEndpoint ne ke left right same) = [],
   endpointWithdrawnGenerations (extensionalCanonicalEndpoint ne ke left right same) = [])
extensionalWithdrawalLists ne ke left right same = (Refl, Refl)
