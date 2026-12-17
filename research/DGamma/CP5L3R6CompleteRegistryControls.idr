module DGamma.CP5L3R6CompleteRegistryControls

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R6PresentRegistryKey
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| The two actual original key lists suffice: an absent/absent row is
||| automatically related; on the right use only the very same map's inverse.
export
0 l3r6CompleteRegistryControls :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {left : Transitions initial leftFinal} -> {right : Transitions initial rightFinal} ->
  {generations : RegistrationGenerationBijection name} ->
  (registrations : RegistrationCorrespondenceByGeneration nameEq generations left right) ->
  (mapping : NameBijection name) ->
  (0 leftRows : (actor : name) -> Elem actor (bindingKeys (bindings (registry leftFinal))) ->
    EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq registrations mapping actor) ->
  (0 rightRows : (actor : name) -> Elem actor (bindingKeys (bindings (registry rightFinal))) ->
    EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq registrations mapping (renameBackward mapping actor)) ->
  (actor : name) -> EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq registrations mapping actor
l3r6CompleteRegistryControls {name} {key} {world} {error} {value} nameEq keyEq {leftFinal} {rightFinal}
  registrations mapping leftRows rightRows actor =
  observe (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry leftFinal)) Refl
    (lookupFiber {name} {key} {value} {world} {error} @{nameEq} (renameForward mapping actor) (registry rightFinal)) Refl
  where
    0 observe :
      (leftRow : Maybe (Fiber name key value world error)) ->
      lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry leftFinal) = leftRow ->
      (rightRow : Maybe (Fiber name key value world error)) ->
      lookupFiber {name} {key} {value} {world} {error} @{nameEq} (renameForward mapping actor) (registry rightFinal) = rightRow ->
      EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq registrations mapping actor
    observe (Just fiber) found _ _ = leftRows actor (l3r6PresentRegistryKey nameEq leftFinal actor fiber found)
    observe Nothing _ (Just fiber) found =
      replace {p = EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq registrations mapping}
        (renameLeftInverse mapping actor) (rightRows (renameForward mapping actor)
          (l3r6PresentRegistryKey nameEq rightFinal (renameForward mapping actor) fiber found))
    observe Nothing leftAbsent Nothing rightAbsent =
      MkEndpointFiberRelatedModuloVestigial (Left (replace
        {p = \rows => MaybeFiberRelatedBy mapping (fst rows) (snd rows)}
        (sym (cong2 (,) leftAbsent rightAbsent)) RenamedAbsent))
