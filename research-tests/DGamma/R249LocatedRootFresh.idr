module DGamma.R249LocatedRootFresh

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionSelectedForeignOrchestration
import DGamma.CP5RetirementHistorySpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Freshness from the checked edge at this actual root occurrence and the
||| tape's aligned dictionaries, not raw-name uniqueness or final presence.
public export
0 r249LocatedRootFresh :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, final : SystemState name key value world error} -> (trace : Transitions initial final) ->
  AlignedTransitions name key world error value nameEq keyEq trace ->
  {root : name} -> {component : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert root Root component) trace) ->
  lookupFiber {name} {key} {value} {world} {error} @{nameEq} root (registry (actionBeforeState birth)) = Nothing
r249LocatedRootFresh {name} {key} {world} {error} {value} nameEq keyEq trace aligned {root} {component} birth =
  read (actionBeforeState birth) (retirementAlignedLocatedRaw name key world error value nameEq keyEq trace aligned (OInsert root Root component) birth)
  where
    0 read : (before : SystemState name key value world error) ->
      applyAction @{nameEq} @{keyEq} (OInsert root Root component) before = Just (transitionTag (locatedTransition birth), actionAfterState birth) ->
      lookupFiber {name} {key} {value} {world} {error} @{nameEq} root (registry before) = Nothing
    read (MkSystemState ambient rows) checked = foreignInsertViewAbsent
      (foreignInsertPlanView nameEq keyEq root Root component ambient rows (transitionTag (locatedTransition birth)) (actionAfterState birth) checked)
