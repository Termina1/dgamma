module DGamma.CP5L3R11CoveredOpening

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Coverage of the original prefix accounts for the actual last opening
||| in that prefix. Transport uses its own dependent split.
public export
0 l3r11CoveredOpening :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {selected : name} ->
  {initial, finalState : SystemState name key value world error} ->
  {tape : Transitions initial finalState} -> {order : List name} ->
  (opening : LastOpeningResult name key world error value nameEq keyEq selected tape) ->
  LifecycleActorsCovered order tape -> Elem selected order
l3r11CoveredOpening {name} {key} {world} {error} {value} {nameEq} {keyEq} {selected} {order} opening covered =
  atBegin (traceBeforeLastOpening opening) (lastOpeningStep opening) (traceAfterLastOpening opening)
    (replace {p = LifecycleActorsCovered order} (sym (openingSplit opening)) covered)
  where
    0 atBegin : {first, before, afterState, end : SystemState name key value world error} ->
      (earlier : Transitions first before) -> (began : BeginStep nameEq keyEq selected before afterState) ->
      (later : Transitions afterState end) ->
      LifecycleActorsCovered order (appendTransitions earlier (MoreTransitions (beginTransition began) later)) ->
      Elem selected order
    atBegin NoTransitions began later (CoveredLifecycleStep _ _ _ member _) = member
    atBegin NoTransitions began later (CoveredOrchestrationStep _ _ noLifecycle _) = case noLifecycle of Refl impossible
    atBegin (MoreTransitions _ tail) began later (CoveredLifecycleStep _ _ _ _ rest) = atBegin tail began later rest
    atBegin (MoreTransitions _ tail) began later (CoveredOrchestrationStep _ _ _ rest) = atBegin tail began later rest
