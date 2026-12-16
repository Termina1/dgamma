module DGamma.CP5L3R49EmptySpineUndo

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R48UndoSpine
import Decidable.Equality

%default total
%unbound_implicits off

||| Once the literal program is exhausted, no remaining physical node can
||| push an inverse. In particular a checked empty Finish adds no undo.
public export
0 l3r49EmptySpineUndo :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {component : Component key value world error} -> {view : View name (dependencies (componentDependencies component))} ->
  {first, finalState : SystemState name key value world error} -> {tape : Transitions first finalState} ->
  {startUndo, endUndo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  L3R48UndoSpine nameEq keyEq actor component view tape [] startUndo endUndo -> startUndo = endUndo
l3r49EmptySpineUndo (L3R48SpineFrame _ _ _ _ _ _ tail) = l3r49EmptySpineUndo tail
l3r49EmptySpineUndo (L3R48SpineEmptyFinish _ _ _ _ _ _ _ _ tail) = l3r49EmptySpineUndo tail
l3r49EmptySpineUndo (L3R48SpineDone _ _ _ _ _ _ _ _) = Refl
