module DGamma.L2R61OwnedEmptyFinishRaw

import Data.List
import Data.List.Elem
import Decidable.Decidable
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus

%default total
%unbound_implicits off

||| Native Finish equation for an opened empty program with empty view.
||| No replacement of any foreign payload occurs in this rule.
export
0 ownedEmptyFinishRaw : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  (parent : Parent name) -> (provisions : CoeffectSpec key) ->
  (ambient : world) -> (cells : Registry name key value world error) ->
  (0 occupied : lookupFiber {name} {key} {world} {error} {value} @{ne} actor cells = Just
    (setFiberLifecycle (freshFiber (MkComponent (MkCoeffectSpec [] UniqueNil) provisions []) parent)
      (Reloading [] id EmptyView))) ->
  applyAction {name} {key} {world} {error} {value} @{ne} @{ke} (LAdvance actor) (MkSystemState ambient cells) = Just (LFinishTag,
    MkSystemState ambient (replaceBinding {key = name} {value = FiberAt name key value world error} @{ne} actor
      (setFiberLifecycle (freshFiber (MkComponent (MkCoeffectSpec [] UniqueNil) provisions []) parent)
        (Active id EmptyView)) cells))
ownedEmptyFinishRaw ne ke actor parent provisions ambient cells occupied = rewrite occupied in Refl
