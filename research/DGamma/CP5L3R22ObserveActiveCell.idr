module DGamma.CP5L3R22ObserveActiveCell

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R22ActiveCell
import DGamma.Metatheory
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect one actual observed lookup. Expose that very row's table,
||| lifecycle callback and view; independently checked component, parent and
||| retirement readbacks pin its indices. No bilateral relation is inferred.
public export
0 l3r22ObserveActiveCell :
  {name : Type} -> (nameEq : DecEq name) -> (actor : name) ->
  (state : SystemState name Void (const Unit) Unit Void) ->
  (component : Component Void (const Unit) Unit Void) -> (parent : Parent name) ->
  (seen : Maybe (Fiber name Void (const Unit) Unit Void)) ->
  lookupFiber @{nameEq} actor (registry state) = seen ->
  map (\fiber => isActive (fiberLifecycle fiber)) seen = Just True ->
  map (\fiber => (fiberParent fiber, retired fiber, fiberComponent fiber)) seen = Just (parent, False, component) ->
  L3R22ActiveCell nameEq actor component parent state
l3r22ObserveActiveCell {name} nameEq actor state component parent seen source active metadata =
  unpack seen source active metadata
  where
    0 notTrue : False = True -> Void
    notTrue Refl impossible
    0 notFalse : True = False -> Void
    notFalse Refl impossible

    0 unpack : (observed : Maybe (Fiber name Void (const Unit) Unit Void)) ->
      lookupFiber @{nameEq} actor (registry state) = observed ->
      map (\fiber => isActive (fiberLifecycle fiber)) observed = Just True ->
      map (\fiber => (fiberParent fiber, retired fiber, fiberComponent fiber)) observed = Just (parent, False, component) ->
      L3R22ActiveCell nameEq actor component parent state
    unpack Nothing _ shape _ = void (nothingIsNotJust shape)
    unpack (Just (MkFiber _ _ _ _ (Inactive _))) _ shape _ = void (notTrue (justInjective shape))
    unpack (Just (MkFiber _ _ _ _ (Unloading _ _ _))) _ shape _ = void (notTrue (justInjective shape))
    unpack (Just (MkFiber _ _ _ _ (Reloading _ _ _))) _ shape _ = void (notTrue (justInjective shape))
    unpack (Just (MkFiber _ _ True _ (Active _ _))) _ _ summary =
      void (notFalse (cong (\(_, flag, _) => flag) (justInjective summary)))
    unpack (Just (MkFiber actualComponent actualParent False table (Active undo view))) found _ summary =
      replace {p = \indices => L3R22ActiveCell nameEq actor (snd indices) (fst indices) state}
        (cong (\(role, _, registered) => (role, registered)) (justInjective summary))
        (MkL3R22ActiveCell table undo view found)
