module DGamma.CP5L3R11DisappearedNameWithdrawn

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| A present-to-absent raw row cannot lie outside a supplied canonical
||| endpoint's withdrawals. This uses the exact outside-R field, not a
||| convention about which raw names a reduction chooses to list.
public export
0 l3r11DisappearedNameWithdrawn :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {original, canonical : SystemState name key value world error} ->
  (endpoint : CanonicalEndpointRelation name key world error value nameEq keyEq original canonical) ->
  (actor : name) ->
  (0 before : isJust (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry original)) = True) ->
  (0 after : lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry canonical) = Nothing) ->
  Elem actor (endpointWithdrawnNames endpoint)
l3r11DisappearedNameWithdrawn nameEq keyEq endpoint actor before after =
  case isElem @{nameEq} actor (endpointWithdrawnNames endpoint) of
    Yes included => included
    No outside => void (cannotRetain (endpointControlsOutside endpoint actor outside) before after)
  where
    0 cannotRetain : {left, right : Maybe (Fiber name key value world error)} ->
      FiberControlMaybeRelated left right -> isJust left = True -> right = Nothing -> Void
    cannotRetain NoControlFibers live _ = case live of Refl impossible
    cannotRetain (SomeControlFibers _) _ absent = case absent of Refl impossible
