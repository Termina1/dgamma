module DGamma.CP5L3R57FirstOriginalForward

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48IteratorStageAtYield
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48OpeningGeneration
import DGamma.CP5L3R48OriginalUndo
import DGamma.CP5L3R48OriginalYieldAtOffset
import DGamma.CP5L3R48ProgramOffset
import DGamma.CP5L3R48StageYield
import DGamma.CP5L3R48StampedYield
import DGamma.CP5L3R56FirstOriginalPath
import DGamma.CP5L3R56ForeignPath
import DGamma.CP5L3R57ExchangeAtYield
import DGamma.CP5L3R57YieldOwnEntries
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce the first exchanged application from the actual empty origin
||| to the actual surviving capture and its physical successor.
public export
0 l3r57FirstOriginalForward :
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
  (isolatedAfter : EffectState name key value world **
    (runTraceEffectTransformation (TraceGenerator (IteratorForwardGenerator
        (l3r48IteratorStageAtYield (stampedYield (l3r48OriginalYieldAtOffset body position))))) (projectEffectState @{nameEq} first) = Just isolatedAfter,
     L3R56ForeignPath keyEq actor tape isolatedAfter
       (projectEffectState @{nameEq} (actionAfterState (atYieldOccurrence (stampedYield (l3r48OriginalYieldAtOffset body position))))),
     bindings (effectTables isolatedAfter actor) = bindings (ownedValues (localTable (stageAfter
       (nativeEvaluation (atYieldNative (stampedYield (l3r48OriginalYieldAtOffset body position)))))))))
l3r57FirstOriginalForward body position empty aligned independent =
  case l3r57ExchangeAtYield (stampedYield (l3r48OriginalYieldAtOffset body position)) independent
      (l3r56FirstOriginalPath body position empty aligned independent) of
    (isolatedAfter ** (ran, exchanged)) => (isolatedAfter ** (ran, exchanged,
      l3r57YieldOwnEntries (atYieldNative (stampedYield (l3r48OriginalYieldAtOffset body position))) exchanged))
