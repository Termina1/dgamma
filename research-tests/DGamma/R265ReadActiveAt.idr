module DGamma.R265ReadActiveAt

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.R265ActiveAt
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the row selected by the native active-endpoint test itself.
public export
0 r265ReadActiveAt : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (owner : name) -> (at : SystemState name key value world error) ->
  activeEndpoint @{nameEq} owner at = True -> R265ActiveAt nameEq owner at
r265ReadActiveAt {name} {key} {world} {error} {value} nameEq owner at active =
  inspect (lookupFiber @{nameEq} {name} {key} {value} {world} {error} owner (registry at)) Refl active
  where
    0 inspect : (seen : Maybe (Fiber name key value world error)) ->
      lookupFiber @{nameEq} {name} {key} {value} {world} {error} owner (registry at) = seen ->
      activeEndpoint @{nameEq} owner at = True -> R265ActiveAt nameEq owner at
    inspect Nothing found shape = void (uninhabited (trans (sym (reduced found)) shape))
      where
        0 reduced : lookupFiber @{nameEq} {name} {key} {value} {world} {error} owner (registry at) = Nothing ->
          activeEndpoint @{nameEq} owner at = False
        reduced absent = rewrite absent in Refl
    inspect (Just (MkFiber component parent retired table life)) found shape =
      readLife life found (trans (sym (reduced found)) shape)
      where
        0 readLife : (observed : Lifecycle key value world error name (dependencies (componentDependencies component))
          (componentProvisions component)) ->
          lookupFiber @{nameEq} {name} {key} {value} {world} {error} owner (registry at) =
            Just (MkFiber component parent retired table observed) ->
          isActive observed = True -> R265ActiveAt nameEq owner at
        readLife (Inactive _) _ impossibleProof = void (uninhabited impossibleProof)
        readLife (Reloading _ _ _) _ impossibleProof = void (uninhabited impossibleProof)
        readLife (Active undo view) exact _ = MkR265ActiveAt component parent retired table undo view exact
        readLife (Unloading _ _ _) _ impossibleProof = void (uninhabited impossibleProof)

        0 reduced : lookupFiber @{nameEq} {name} {key} {value} {world} {error} owner (registry at) =
            Just (MkFiber component parent retired table life) ->
          activeEndpoint @{nameEq} owner at = isActive life
        reduced exact = rewrite exact in Refl
