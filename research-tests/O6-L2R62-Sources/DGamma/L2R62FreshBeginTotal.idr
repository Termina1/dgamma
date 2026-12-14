module DGamma.L2R62FreshBeginTotal

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R61OwnedBeginRaw

%default total
%unbound_implicits off

||| For a fresh dependency-free component, the reached Begin row really
||| is Reloading. CP3's per-edge test is then vacuous at this edge alone.
export
0 freshBeginTotal : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> (parent : Parent name) ->
  (provisions : CoeffectSpec key) -> (program : List (StepEffect key value world error [] provisions)) ->
  (0 before, opened : SystemState name key value world error) ->
  (0 found : lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry before) =
    Just (freshFiber (MkComponent (MkCoeffectSpec [] UniqueNil) provisions program) parent)) ->
  (0 began : checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke}
    (LBegin actor) before = Just (LBeginTag, opened)) ->
  TransitionComponentTotal ne ke (Fired {before} {afterState = opened} ne ke (LBegin actor) LBeginTag began)
freshBeginTotal {name} {key} {world} {error} {value} ne ke actor parent provisions program (MkSystemState ambient cells) opened found began =
  refuteActive
  where
    base : Fiber name key value world error
    base = freshFiber (MkComponent (MkCoeffectSpec [] UniqueNil) provisions program) parent

    row : Fiber name key value world error
    row = setFiberLifecycle base (Reloading program id EmptyView)

    openCells : Registry name key value world error
    openCells = replaceBinding {key = name} {value = FiberAt name key value world error} @{ne} actor row cells

    0 reached : lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry opened) = Just row
    reached = replace {p = \s => lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry s) = Just row}
      (cong snd (justInjective (trans (sym (ownedBeginRaw ne ke actor parent provisions program ambient cells found))
        (checkedActionProjects ne ke (LBegin actor) (MkSystemState ambient cells) opened LBeginTag began))))
      (lookupReplacedFiber {name} {key} {world} {error} {value} @{ne} actor base row cells found)

    0 inactive : isActive (fiberLifecycle row) = True -> Void
    inactive Refl impossible

    0 refuteActive : TransitionComponentTotal ne ke
      (Fired {before = MkSystemState ambient cells} {afterState = opened} ne ke (LBegin actor) LBeginTag began)
    refuteActive fiber readback live = case justInjective (trans (sym reached) readback) of
      Refl => absurd (inactive live)
