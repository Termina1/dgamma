module DGamma.CP5L3R49SpineInverseAt

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48ProgramOffset
import DGamma.CP5L3R48StageYield
import DGamma.CP5L3R48UndoSpine
import Decidable.Equality

%default total
%unbound_implicits off

||| Project just the primitive inverse on the exact literal offset of
||| an original spine. A Frame changes the physical cursor only.
public export
0 l3r49SpineInverseAt :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {component : Component key value world error} -> {view : View name (dependencies (componentDependencies component))} ->
  {first, finalState : SystemState name key value world error} -> {tape : Transitions first finalState} ->
  {program, rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} -> {offset : Nat} ->
  {startUndo, endUndo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  L3R48UndoSpine nameEq keyEq actor component view tape program startUndo endUndo ->
  L3R48ProgramOffset program offset step rest ->
  LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)
l3r49SpineInverseAt (L3R48SpineFrame _ _ _ _ _ _ tail) position = l3r49SpineInverseAt tail position
l3r49SpineInverseAt (L3R48SpineYield _ _ _ _ _ native _) L3R48OffsetHere = stageInverse (nativeEvaluation native)
l3r49SpineInverseAt (L3R48SpineYield _ _ _ _ _ _ tail) (L3R48OffsetThere position) = l3r49SpineInverseAt tail position
l3r49SpineInverseAt (L3R48SpineEmptyFinish _ _ _ _ _ _ _ _ _) position = case position of _ impossible
l3r49SpineInverseAt (L3R48SpineDone _ _ _ _ _ _ _ _) position = case position of _ impossible
