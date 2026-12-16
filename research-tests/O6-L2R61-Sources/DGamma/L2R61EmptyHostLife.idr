module DGamma.L2R61EmptyHostLife

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.L2R61OwnedHostLife
import DGamma.L2R61OwnedBeginRaw
import DGamma.L2R61OwnedEmptyFinishRaw

%default total
%unbound_implicits off

||| Empty dependencies and empty program give actual Begin/Finish host
||| rules over every registry finding the specified fresh cell.
public export
0 emptyHostLife : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> (ambient : world) ->
  (parent : Parent name) -> (provisions : CoeffectSpec key) ->
  OwnedHostLife {name} {key} {world} {error} {value} ne ke actor ambient
emptyHostLife {name} {key} {world} {error} {value} ne ke actor ambient parent provisions =
  MkOwnedHostLife base (setFiberLifecycle base (Reloading [] id EmptyView))
    (setFiberLifecycle base (Active id EmptyView))
    (ownedBeginRaw ne ke actor parent provisions [] ambient)
    (ownedEmptyFinishRaw ne ke actor parent provisions ambient)
  where
    base : Fiber name key value world error
    base = freshFiber (MkComponent (MkCoeffectSpec [] UniqueNil) provisions []) parent
