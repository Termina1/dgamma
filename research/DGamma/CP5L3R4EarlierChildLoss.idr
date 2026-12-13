module DGamma.CP5L3R4EarlierChildLoss

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| If a real original child has a childless parent in the survivor, it
||| belongs to this transition's raw withdrawals. Outside those withdrawals
||| the exact same parent edge would still be observed in the survivor.
export
0 l3r4ChildLostInWithdrawal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {original, survivor : SystemState name key value world error} ->
  (endpoint : CanonicalEndpointRelation name key world error value nameEq keyEq original survivor) ->
  (parent, child : name) -> (fiber : Fiber name key value world error) ->
  (0 found : lookupFiber {name} {key} {value} {world} {error} @{nameEq} child (registry original) = Just fiber) ->
  (0 parentOf : fiberParent fiber = ChildOf parent) ->
  (0 survivorChildless : hasChild {name} {key} {value} {world} {error} @{nameEq} parent (registry survivor) = False) ->
  Elem child (endpointWithdrawnNames endpoint)
l3r4ChildLostInWithdrawal {name} {key} {world} {error} {value} nameEq keyEq {original} {survivor}
  endpoint parent child fiber found parentOf survivorChildless =
    case isElem @{nameEq} child (endpointWithdrawnNames endpoint) of
      Yes member => member
      No outside => void (cannotRetain (endpointControlsOutside endpoint child outside) Refl found)
  where
    0 sameParent : {left, right : Fiber name key value world error} ->
      FiberControlRelated left right -> fiberParent left = fiberParent right
    sameParent (FibersControlRelated _ _ _ _ _ _ _ _ parents _ _) = parents

    0 foundParent : {observed : Fiber name key value world error} ->
      Just observed = Just fiber -> fiberParent observed = fiberParent fiber
    foundParent Refl = Refl

    0 cannotRetain : {left, right : Maybe (Fiber name key value world error)} ->
      FiberControlMaybeRelated left right ->
      lookupFiber {name} {key} {value} {world} {error} @{nameEq} child (registry survivor) = right ->
      left = Just fiber -> Void
    cannotRetain NoControlFibers observed before = case before of Refl impossible
    cannotRetain (SomeControlFibers {right} related) observed before =
      noChildLookupParentDistinct {name} {key} {value} {world} {error} nameEq parent child right (registry survivor)
        survivorChildless observed
        (trans (sym (sameParent related)) (trans (foundParent before) parentOf))
