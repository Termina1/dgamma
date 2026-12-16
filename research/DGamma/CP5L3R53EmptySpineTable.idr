module DGamma.CP5L3R53EmptySpineTable

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R48UndoSpine
import DGamma.CP5L3R53OwnTableFrame
import DGamma.Metatheory
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| From an empty remaining program, follow the real physical suffix.
||| No effectful write is possible; even an empty Finish keeps this table.
public export
0 l3r53EmptySpineTable :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {component : Component key value world error} -> {view : View name (dependencies (componentDependencies component))} ->
  {first, last : SystemState name key value world error} -> {tape : Transitions first last} ->
  {startUndo, endUndo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  L3R48UndoSpine nameEq keyEq actor component view tape [] startUndo endUndo ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  (startCell, endCell : Fiber name key value world error) ->
  lookupFiber @{nameEq} actor (registry first) = Just startCell ->
  lookupFiber @{nameEq} actor (registry last) = Just endCell ->
  ownedValues (fiberTable startCell) = ownedValues (fiberTable endCell)
l3r53EmptySpineTable {nameEq} {keyEq} {actor} (L3R48SpineFrame _ _ _ _ _ role tail)
    (AlignedStep action tag paid _ aligned) startCell endCell startFound endFound =
  case l3r53OwnTableFrame nameEq keyEq actor action tag paid role startCell startFound of
    (next ** (nextFound, same)) => trans same (l3r53EmptySpineTable tail aligned next endCell nextFound endFound)
l3r53EmptySpineTable {component} {view} {startUndo}
    (L3R48SpineEmptyFinish _ _ _ _ _ {parent} {bit} {table} _ source target tail)
    (AlignedStep _ _ _ _ aligned) startCell endCell startFound endFound =
  trans (cong (\cell => ownedValues (fiberTable cell)) (justInjective (trans (sym startFound) source)))
    (l3r53EmptySpineTable tail aligned (MkFiber component parent bit table (Active startUndo view)) endCell target endFound)
l3r53EmptySpineTable (L3R48SpineDone _ _ _ _ _ _ source target) _ _ _ startFound endFound =
  trans (cong (\cell => ownedValues (fiberTable cell)) (justInjective (trans (sym startFound) source)))
    (cong (\cell => ownedValues (fiberTable cell)) (justInjective (trans (sym target) endFound)))
