module DGamma.CP5NativeEpisodeControls

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionFrameCore
import DGamma.CP4DeletionSelectedForeignLifecycleAnchorOpen
import DGamma.CP5L3R47ActiveAtLookup
import DGamma.CP5L3R47ProviderOfInstalled
import DGamma.CP5L3R47SelectedInstalled
import DGamma.CP5L3R65ActiveRow
import DGamma.CP5L3R65ReadActiveRow
import DGamma.Metatheory
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| A provider scan (not a general registry lookup) only queries an Active
||| row and its installed key. Exact projected rows and Active membership
||| therefore transport these observations without matching inactive fields.
0 nativeProviderTransport :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (image : name -> name) ->
  (left, right : SystemState name key value world error) ->
  registryWellFormed @{nameEq} @{keyEq} right = True ->
  ((actor : name) -> supportedActiveAt @{nameEq} actor left = True ->
    supportedActiveAt @{nameEq} (image actor) right = True) ->
  ((actor : name) -> bindings (effectTables (projectEffectState @{nameEq} left) actor) =
    bindings (effectTables (projectEffectState @{nameEq} right) (image actor))) ->
  (wanted : key) -> (actor : name) ->
  providerOf @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
    wanted (registry left) = Just actor ->
  providerOf @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
    wanted (registry right) = Just (image actor)
nativeProviderTransport {name} {key} {world} {error} {value} nameEq keyEq image left right valid active rows wanted actor selected =
  case providerOfSound nameEq keyEq wanted actor (registry left) selected of
    source => target source (l3r65ReadActiveRow nameEq right (image actor)
      (active actor (trans (l3r47ActiveAtLookup nameEq left actor (providerOfFiber source) (providerOfLookup source))
        (providerOfActive source))))
  where
    0 sameMember : (l, r : CoeffectContext key value) -> bindings l = bindings r ->
      memberKey @{keyEq} wanted l = memberKey @{keyEq} wanted r
    sameMember (MkCoeffectContext _ _) (MkCoeffectContext _ _) eq =
      cong (\entries => isJust (lookupEntries @{keyEq} {value = value} wanted entries)) eq

    0 target : ProviderOfSound name key world error value nameEq keyEq wanted actor (registry left) ->
      L3R65ActiveRow nameEq right (image actor) ->
      providerOf @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
        wanted (registry right) = Just (image actor)
    target source (MkL3R65ActiveRow comp parent bit table undo view found) =
      l3r47ProviderOfInstalled nameEq keyEq wanted (registry right)
        (registryWellFormedPairwiseOpenAnchor nameEq keyEq right valid) (image actor)
        (MkFiber comp parent bit table (Active undo view)) found Refl
        (trans (sym (sameMember (ownedValues (fiberTable (providerOfFiber source))) (ownedValues table)
           (trans (sym (cong bindings (projectedActorTable nameEq actor left (providerOfFiber source) (providerOfLookup source))))
             (trans (rows actor) (cong bindings (projectedActorTable nameEq (image actor) right
               (MkFiber comp parent bit table (Active undo view)) found))))))
          (l3r47SelectedInstalled source))
