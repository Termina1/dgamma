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
