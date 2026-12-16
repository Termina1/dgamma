module DGamma.CP5L3R62ReadActiveBlock

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R60EpisodeOrigin
import DGamma.CP5L3R61CapturedBlock
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R62ActorAt
import DGamma.CP5L3R62ProgramAt
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the completed program count and exact captured word at an actual
||| Active lookup. The argument and the invariant are about the same cut.
public export
0 l3r62ReadActiveBlock :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, cut, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {physical : Transitions first cut} -> {selected : List (L3R61Forward whole)} ->
  {component : Component key value world error} -> {parent : Parent name} -> {bit : Bool} ->
  {table : OwnedTable key value (componentProvisions component)} ->
  {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {view : View name (dependencies (componentDependencies component))} ->
  (0 actual : lookupFiber @{nameEq} actor (registry cut) = Just (MkFiber component parent bit table (Active undo view))) ->
  L3R62ActorAt nameEq keyEq actor whole physical selected ->
  (stamp : L3R60EpisodeOrigin nameEq keyEq actor whole physical **
   (length selected = length (componentProgram component),
    L3R61CapturedBlock nameEq keyEq actor whole (locatedActionOrdinal (episodeBegin stamp)) component cut
      (actionAfterState (episodeBegin stamp)) id undo selected))
l3r62ReadActiveBlock {nameEq} {actor} {cut} {component} {parent} {bit} {table} {undo} {view} actual (L3R62Off _ _ _ _ _ absent) =
  absurd (trans (sym absent) (installedAtFound nameEq actor cut (MkFiber component parent bit table (Active undo view)) actual))
l3r62ReadActiveBlock {name} {key} {world} {error} {value} {nameEq} {keyEq} {actor} {cut} {whole} {physical} {selected} actual
    (L3R62On _ _ _ _ _ {component} {parent} {bit} {table} {life} found program stamp block) =
  replace {p = outputAt} (justInjective (trans (sym found) actual)) (fromProgram life program block)
  where
    0 outputAt : Fiber name key value world error -> Type
    outputAt (MkFiber c _ _ _ (Active current _)) =
      (opening : L3R60EpisodeOrigin nameEq keyEq actor whole physical **
       (length selected = length (componentProgram c),
        L3R61CapturedBlock nameEq keyEq actor whole (locatedActionOrdinal (episodeBegin opening)) c cut
          (actionAfterState (episodeBegin opening)) id current selected))
    outputAt _ = ()

    0 fromProgram :
      {stored : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
      (observed : Lifecycle key value world error name (dependencies (componentDependencies component)) (componentProvisions component)) ->
      L3R62ProgramAt {name} {whole} component selected stored observed ->
      L3R61CapturedBlock nameEq keyEq actor whole (locatedActionOrdinal (episodeBegin stamp)) component cut
        (actionAfterState (episodeBegin stamp)) id stored selected -> outputAt (MkFiber component parent bit table observed)
    fromProgram (Active _ _) (L3R62Active _ _ count) captured = (stamp ** (count, captured))
    fromProgram (Reloading _ _ _) _ _ = ()
    fromProgram (Unloading _ _ _) _ _ = ()
    fromProgram (Inactive _) _ _ = ()
