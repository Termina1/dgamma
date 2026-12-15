module DGamma.R253BirthFound

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionSelectedForeignOrchestration
import DGamma.CP5RetirementHistorySpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Read back the full fresh row (not only presence or an inactive bit)
||| at the actual endpoint of one checked insertion occurrence.
public export
0 r253BirthFound :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, final : SystemState name key value world error} -> (trace : Transitions initial final) ->
  AlignedTransitions name key world error value nameEq keyEq trace ->
  {actor : name} -> {parent : Parent name} -> {component : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert actor parent component) trace) ->
  lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry (actionAfterState birth)) =
    Just (freshFiber component parent)
r253BirthFound {name} {key} {world} {error} {value} nameEq keyEq trace aligned {actor} {parent} {component} birth =
  born (actionBeforeState birth) (retirementAlignedLocatedRaw name key world error value nameEq keyEq trace aligned
    (OInsert actor parent component) birth)
  where
    0 born : (before : SystemState name key value world error) ->
      applyAction @{nameEq} @{keyEq} (OInsert actor parent component) before =
        Just (transitionTag (locatedTransition birth), actionAfterState birth) ->
      lookupFiber @{nameEq} actor (registry (actionAfterState birth)) = Just (freshFiber component parent)
    born (MkSystemState ambient rows) checked = foreignInsertTargetFound
      (foreignInsertPlanView nameEq keyEq actor parent component ambient rows (transitionTag (locatedTransition birth))
        (actionAfterState birth) checked)
