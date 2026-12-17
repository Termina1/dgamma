module DGamma.CP5L3R62ReadRunningBlock

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R60EpisodeOrigin
import DGamma.CP5L3R61CapturedBlock
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Lands
import DGamma.CP5L3R62ActorAt
import DGamma.CP5L3R62ProgramAt
import DGamma.Metatheory
import Data.List
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Identify the inventory's running block with an actual Reloading lookup
||| at this same cut. Transport along equality of the one observed row;
||| neither its Begin witness nor its native capture word is recomputed.
public export
0 l3r62ReadRunningBlock :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, cut, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {physical : Transitions first cut} -> {selected : List (L3R61Forward whole)} ->
  {component : Component key value world error} -> {parent : Parent name} -> {bit : Bool} ->
  {table : OwnedTable key value (componentProvisions component)} ->
  {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {view : View name (dependencies (componentDependencies component))} ->
  {remaining : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  (0 actual : lookupFiber @{nameEq} actor (registry cut) = Just (MkFiber component parent bit table (Reloading remaining undo view))) ->
  L3R62ActorAt nameEq keyEq actor whole physical selected ->
  (stamp : L3R60EpisodeOrigin nameEq keyEq actor whole physical **
   consumed : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)) **
   (componentProgram component = consumed ++ remaining, length selected = length consumed,
    All (\letter => l3r61Lands letter = False) selected,
    L3R61CapturedBlock nameEq keyEq actor whole (locatedActionOrdinal (episodeBegin stamp)) component cut
      (actionAfterState (episodeBegin stamp)) id undo selected))
l3r62ReadRunningBlock {nameEq} {actor} {cut} {component} {parent} {bit} {table} {undo} {view} {remaining} actual
    (L3R62Off _ _ _ _ _ absent) = absurd (trans (sym absent)
      (installedAtFound nameEq actor cut (MkFiber component parent bit table (Reloading remaining undo view)) actual))
l3r62ReadRunningBlock {name} {key} {world} {error} {value} {nameEq} {keyEq} {actor} {cut} {whole} {physical} {selected} actual
    (L3R62On _ _ _ _ _ {component} {parent} {bit} {table} {life} found program stamp block) =
  replace {p = outputAt} (justInjective (trans (sym found) actual)) (fromProgram life program block)
  where
    0 outputAt : Fiber name key value world error -> Type
    outputAt (MkFiber c _ _ _ (Reloading suffix current _)) =
      (opening : L3R60EpisodeOrigin nameEq keyEq actor whole physical **
       consumed : List (StepEffect key value world error (dependencies (componentDependencies c)) (componentProvisions c)) **
       (componentProgram c = consumed ++ suffix, length selected = length consumed,
        All (\letter => l3r61Lands letter = False) selected,
        L3R61CapturedBlock nameEq keyEq actor whole (locatedActionOrdinal (episodeBegin opening)) c cut
          (actionAfterState (episodeBegin opening)) id current selected))
    outputAt _ = ()

    0 fromProgram :
      {stored : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
      (observed : Lifecycle key value world error name (dependencies (componentDependencies component)) (componentProvisions component)) ->
      L3R62ProgramAt {name} {whole} component selected stored observed ->
      L3R61CapturedBlock nameEq keyEq actor whole (locatedActionOrdinal (episodeBegin stamp)) component cut
        (actionAfterState (episodeBegin stamp)) id stored selected -> outputAt (MkFiber component parent bit table observed)
    fromProgram (Reloading _ _ _) (L3R62Reloading _ _ consumed split count running) captured =
      (stamp ** consumed ** (split, count, running, captured))
    fromProgram (Active _ _) _ _ = ()
    fromProgram (Unloading _ _ _) _ _ = ()
    fromProgram (Inactive _) _ _ = ()
