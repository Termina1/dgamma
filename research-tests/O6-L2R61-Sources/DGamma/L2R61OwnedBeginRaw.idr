module DGamma.L2R61OwnedBeginRaw

import Data.List
import Data.List.Elem
import Decidable.Decidable
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus

%default total
%unbound_implicits off

||| Native Begin equation with an empty dependency view. The complete
||| replacement row is shared across any two registries finding this cell.
export
0 ownedBeginRaw : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  (parent : Parent name) -> (provisions : CoeffectSpec key) ->
  (program : List (StepEffect key value world error [] provisions)) ->
  (ambient : world) -> (cells : Registry name key value world error) ->
  (0 occupied : lookupFiber {name} {key} {world} {error} {value} @{ne} actor cells = Just
    (freshFiber (MkComponent (MkCoeffectSpec [] UniqueNil) provisions program) parent)) ->
  applyAction {name} {key} {world} {error} {value} @{ne} @{ke} (LBegin actor) (MkSystemState ambient cells) = Just (LBeginTag,
    MkSystemState ambient (replaceBinding {key = name} {value = FiberAt name key value world error} @{ne} actor
      (setFiberLifecycle (freshFiber (MkComponent (MkCoeffectSpec [] UniqueNil) provisions program) parent)
        (Reloading program id EmptyView)) cells))
ownedBeginRaw ne ke actor parent provisions program ambient cells occupied = rewrite occupied in Refl
