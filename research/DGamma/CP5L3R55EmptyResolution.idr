module DGamma.CP5L3R55EmptyResolution

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Success of the fixed resolver at an empty registry rules out its
||| very first demanded provider. No earlier installed view is assumed.
public export
0 l3r55EmptyResolution :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (deps : List key) -> (view : View name deps) ->
  (state : SystemState name key value world error) -> bindings (registry state) = [] ->
  (values : DepValues key value deps) ->
  resolveCommittedValues @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
    deps view (registry state) = Just values -> deps = []
l3r55EmptyResolution nameEq keyEq [] EmptyView state empty values read = Refl
l3r55EmptyResolution {world} {error} {value} nameEq keyEq (k :: ks) (ProviderView provider tailView)
    state empty values read = case trans (sym missing) read of Refl impossible
  where
    0 missing : resolveCommittedValues @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
      (k :: ks) (ProviderView provider tailView) (registry state) = Nothing
    missing = rewrite lookupFiberEmptyRegistry nameEq provider state empty in Refl
