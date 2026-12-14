module DGamma.L2R62EmptyFinishTotal

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R61OwnedBeginRaw
import DGamma.L2R61OwnedEmptyFinishRaw
import DGamma.L2R61OwnedHostLife
import DGamma.L2R62CheckedHostReadback

%default total
%unbound_implicits off

||| Follow a fresh keyless empty-program row through the actual pair.
||| Its final reached Active row has no provision obligations, unlike
||| an empty-program row declaring a provision key.
export
0 emptyFinishTotal : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> (parent : Parent name) ->
  (0 before, opened, finished : SystemState name key value world error) ->
  (0 found : lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry before) =
    Just (freshFiber (MkComponent (MkCoeffectSpec [] UniqueNil) (MkCoeffectSpec [] UniqueNil) []) parent)) ->
  (0 began : checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke}
    (LBegin actor) before = Just (LBeginTag, opened)) ->
  (0 ended : checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke}
    (LAdvance actor) opened = Just (LFinishTag, finished)) ->
  (lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry finished) =
      Just (setFiberLifecycle (freshFiber (MkComponent (MkCoeffectSpec [] UniqueNil) (MkCoeffectSpec [] UniqueNil) []) parent)
        (Active id EmptyView)),
   TransitionComponentTotal ne ke (Fired {before = opened} {afterState = finished} ne ke (LAdvance actor) LFinishTag ended))
emptyFinishTotal {name} {key} {world} {error} {value} ne ke actor parent (MkSystemState ambient cells) opened finished found began ended =
  case checkedHostReadback host cells opened finished found began ended of
    (_, afterRead) => (afterRead, atRow afterRead)
  where
    base : Fiber name key value world error
    base = freshFiber (MkComponent (MkCoeffectSpec [] UniqueNil) (MkCoeffectSpec [] UniqueNil) []) parent

    row : Fiber name key value world error
    row = setFiberLifecycle base (Active id EmptyView)

    host : OwnedHostLife {name} {key} {world} {error} {value} ne ke actor ambient
    host = MkOwnedHostLife base (setFiberLifecycle base (Reloading [] id EmptyView)) row
      (ownedBeginRaw ne ke actor parent (MkCoeffectSpec [] UniqueNil) [] ambient)
      (ownedEmptyFinishRaw ne ke actor parent (MkCoeffectSpec [] UniqueNil) ambient)

    0 atRow : (0 foundRow : lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry finished) = Just row) ->
      TransitionComponentTotal ne ke (Fired {before = opened} {afterState = finished} ne ke (LAdvance actor) LFinishTag ended)
    atRow foundRow reached actual _ = case justInjective (trans (sym foundRow) actual) of
      Refl => \item, listed => absurd listed
