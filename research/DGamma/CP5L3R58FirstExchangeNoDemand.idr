module DGamma.CP5L3R58FirstExchangeNoDemand

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionFrameCore
import DGamma.CP5L3R48OriginalUndo
import DGamma.CP5L3R48OriginalYieldAtOffset
import DGamma.CP5L3R48ProgramOffset
import DGamma.CP5L3R48StampedYield
import DGamma.CP5L3R55EmptyResolution
import DGamma.CP5L3R57FirstOriginalForward
import DGamma.CP5L3R57LocatedForwardSuccess
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| The first actual exchanged stage resolves at the common empty origin.
||| Its observed success rules out a nonempty declaration.
public export
0 l3r58FirstExchangeNoDemand :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last : SystemState name key value world error} -> {tape : Transitions first last} ->
  {component : Component key value world error} -> {view : View name (dependencies (componentDependencies component))} ->
  {parent : Parent name} -> {bit : Bool} -> {table : OwnedTable key value (componentProvisions component)} ->
  {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  (body : L3R48OriginalUndo nameEq keyEq actor tape component parent bit table undo view) ->
  (position : L3R48ProgramOffset (componentProgram component) Z step rest) ->
  (0 empty : bindings (registry first) = []) ->
  AlignedTransitions name key world error value nameEq keyEq tape -> TraceIndependent name key world error value keyEq tape ->
  dependencies (componentDependencies component) = []
l3r58FirstExchangeNoDemand {nameEq} {keyEq} {first} {component} {view} body position empty aligned independent =
  case l3r57FirstOriginalForward body position empty aligned independent of
    (image ** (ran, _, _)) => case l3r57LocatedForwardSuccess (stampedYield (l3r48OriginalYieldAtOffset body position))
        (projectEffectState @{nameEq} first) image ran of
      (capability ** _ ** _ ** (resolved, _, _)) =>
        l3r55EmptyResolution nameEq keyEq (dependencies (componentDependencies component)) view first empty capability
          (trans (sym (resolveEffectValuesProjected nameEq keyEq (dependencies (componentDependencies component)) view first)) resolved)
