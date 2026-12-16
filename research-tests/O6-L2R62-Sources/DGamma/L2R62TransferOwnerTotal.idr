module DGamma.L2R62TransferOwnerTotal

import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3

%default total
%unbound_implicits off

||| CP3's boundary depends only on the acting owner's reached row. The
||| two states and transition proof objects need not be equal.
export
0 transferOwnerTotal : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  {0 leftBefore, leftAfter, rightBefore, rightAfter : SystemState name key value world error} ->
  (left : Transition leftBefore leftAfter) -> (right : Transition rightBefore rightAfter) ->
  (0 sameRow : lookupFiber {name} {key} {world} {error} {value} @{ne} (actionOwner (transitionAction left)) (registry leftAfter) =
    lookupFiber {name} {key} {world} {error} {value} @{ne} (actionOwner (transitionAction right)) (registry rightAfter)) ->
  (0 leftTotal : TransitionComponentTotal ne ke left) -> TransitionComponentTotal ne ke right
transferOwnerTotal ne ke left right sameRow leftTotal reached actual live =
  leftTotal reached (trans sameRow actual) live
