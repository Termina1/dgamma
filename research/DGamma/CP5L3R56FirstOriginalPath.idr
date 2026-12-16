module DGamma.CP5L3R56FirstOriginalPath

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R48OpeningGeneration
import DGamma.CP5L3R48OriginalUndo
import DGamma.CP5L3R48OriginalYieldAtOffset
import DGamma.CP5L3R48ProgramOffset
import DGamma.CP5L3R48StampedYield
import DGamma.CP5L3R51OriginalSpanAtOffset
import DGamma.CP5L3R56FirstSpanPath
import DGamma.CP5L3R56ForeignPath
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce the path on the R48 surviving Active body. Both the actual
||| generation-stamped yield and its intervening R51 span are read back.
public export
0 l3r56FirstOriginalPath :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {initial, finalState : SystemState name key value world error} -> {tape : Transitions initial finalState} ->
  {component : Component key value world error} -> {parent : Parent name} -> {bit : Bool} ->
  {table : OwnedTable key value (componentProvisions component)} ->
  {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {view : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  (body : L3R48OriginalUndo nameEq keyEq actor tape component parent bit table undo view) ->
  (position : L3R48ProgramOffset (componentProgram component) Z step rest) ->
  (0 empty : bindings (registry initial) = []) ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  TraceIndependent name key world error value keyEq tape ->
  L3R56ForeignPath keyEq actor tape (projectEffectState @{nameEq} initial)
    (projectEffectState @{nameEq} (actionBeforeState (atYieldOccurrence (stampedYield (l3r48OriginalYieldAtOffset body position)))))
l3r56FirstOriginalPath body position empty aligned independent =
  l3r56FirstSpanPath (nativeOpening body) (atYieldOccurrence (stampedYield (l3r48OriginalYieldAtOffset body position)))
    (l3r51OriginalSpanAtOffset body position) empty aligned independent
