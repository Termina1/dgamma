module DGamma.CP5L3R62CloseOwn

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R60EpisodeOrigin
import DGamma.CP5L3R60Unload
import DGamma.CP5L3R61CapturedBlock
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Partition
import DGamma.CP5L3R61PrefixPlan
import DGamma.CP5L3R62ActorAt
import DGamma.CP5L3R62ProgramAt
import DGamma.Metatheory
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Close the owner on the actual checked Unload. Its current inventory
||| supplies the exact source lookup, old Begin, and selected undo block.
||| No independently extracted close/stamp has to be identified with them.
public export
0 l3r62CloseOwn :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, before, afterState, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (physical : Transitions first before) -> {letters, selected, complement : List (L3R61Forward whole)} ->
  (0 checked : checkedApplyAction @{nameEq} @{keyEq} (LUnload actor) before = Just (LUnloadTag, afterState)) ->
  (0 remaining : Transitions afterState last) ->
  (0 split : appendTransitions physical (MoreTransitions (Fired nameEq keyEq (LUnload actor) LUnloadTag checked) remaining) = whole) ->
  L3R61PrefixPlan nameEq keyEq whole physical letters -> L3R61Partition actor letters selected complement ->
  L3R62ActorAt nameEq keyEq actor whole physical selected ->
  (L3R61PrefixPlan nameEq keyEq whole (appendTransitions physical (MoreTransitions (Fired nameEq keyEq (LUnload actor) LUnloadTag checked) NoTransitions)) complement,
   L3R62ActorAt nameEq keyEq actor whole (appendTransitions physical (MoreTransitions (Fired nameEq keyEq (LUnload actor) LUnloadTag checked) NoTransitions)) [])
l3r62CloseOwn nameEq keyEq actor {before} {afterState} physical checked remaining split previous partitioned
    (L3R62Off _ _ _ _ _ absent) =
  case lUnloadBoundary nameEq keyEq actor before afterState LUnloadTag
      (checkedActionProjects nameEq keyEq (LUnload actor) before afterState LUnloadTag checked) of
    (_, wasInstalled, _) => absurd (trans (sym absent) wasInstalled)
l3r62CloseOwn {name} {key} {world} {error} {value} nameEq keyEq actor {first}
    {before = MkSystemState ambient rows} {afterState} {last} {whole} physical {selected} {complement}
    checked remaining split previous partitioned
    (L3R62On _ _ _ _ _ {component} {parent} {bit} {table} {life} found program stamp block) =
  finish life found program block
  where
    0 next : Transitions first afterState
    next = appendTransitions physical (MoreTransitions (Fired nameEq keyEq (LUnload actor) LUnloadTag checked) NoTransitions)

    0 closing : L3R60Unload whole
    closing = MkL3R60Unload nameEq keyEq actor
      (MkLocatedActionOccurrence (MkSystemState ambient rows) afterState physical
        (Fired nameEq keyEq (LUnload actor) LUnloadTag checked) remaining Refl split)
      (MkUnloadStep checked) Refl stamp

    0 raw : applyAction @{nameEq} @{keyEq} (LUnload actor) (MkSystemState ambient rows) = Just (LUnloadTag, afterState)
    raw = checkedActionProjects nameEq keyEq (LUnload actor) (MkSystemState ambient rows) afterState LUnloadTag checked

    0 refuse : applyAction {name} {key} {world} {error} {value} @{nameEq} @{keyEq}
      (LUnload actor) (MkSystemState ambient rows) = Nothing -> Void
    refuse none = nothingIsNotJust (trans (sym none) raw)

    0 finish :
      {stored : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
      (observed : Lifecycle key value world error name (dependencies (componentDependencies component)) (componentProvisions component)) ->
      (0 row : lookupFiber @{nameEq} actor rows = Just (MkFiber component parent bit table observed)) ->
      L3R62ProgramAt {name} {whole} component selected stored observed ->
      L3R61CapturedBlock nameEq keyEq actor whole (locatedActionOrdinal (episodeBegin stamp)) component
        (MkSystemState ambient rows) (actionAfterState (episodeBegin stamp)) id stored selected ->
      (L3R61PrefixPlan nameEq keyEq whole next complement, L3R62ActorAt nameEq keyEq actor whole next [])
    finish (Inactive _) row _ _ = void (refuse (rewrite row in Refl))
    finish (Reloading _ _ _) row _ _ = void (refuse (rewrite row in Refl))
    finish (Active _ _) row _ _ = void (refuse (rewrite row in Refl))
    finish (Unloading _ _ _) row (L3R62Unloading _ _ _ _ _ _) captured =
      (L3R61PrefixClose nameEq keyEq whole closing Refl Refl partitioned captured row previous,
       L3R62Off nameEq keyEq actor whole next (snd (snd (lUnloadBoundary nameEq keyEq actor
         (MkSystemState ambient rows) afterState LUnloadTag raw))))
