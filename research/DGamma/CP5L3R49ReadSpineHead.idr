module DGamma.CP5L3R49ReadSpineHead

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48ProgramOffset
import DGamma.CP5L3R48StageYield
import DGamma.CP5L3R48UndoSpine
import DGamma.CP5L3R49SpineHead
import DGamma.CP5L3R49SpineInverseAt
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Skip only this side's physical Frames at a nonempty program cursor,
||| then return its own first Yield and literal continuation.
public export
0 l3r49ReadSpineHead :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {component : Component key value world error} -> {view : View name (dependencies (componentDependencies component))} ->
  {first, finalState : SystemState name key value world error} -> {tape : Transitions first finalState} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  {startUndo, endUndo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  (spine : L3R48UndoSpine nameEq keyEq actor component view tape (step :: rest) startUndo endUndo) ->
  L3R49SpineHead spine
l3r49ReadSpineHead (L3R48SpineFrame _ _ _ _ _ _ tail) =
  case l3r49ReadSpineHead tail of
    MkL3R49SpineHead origin target fired residual native remaining hereRead thereRead =>
      MkL3R49SpineHead origin target fired residual native remaining hereRead thereRead
l3r49ReadSpineHead (L3R48SpineYield _ _ _ _ _ {first} {middle} {edge} {tail} native remaining) =
  MkL3R49SpineHead first middle edge tail native remaining Refl (\_ => Refl)
