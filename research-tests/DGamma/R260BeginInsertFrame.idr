module DGamma.R260BeginInsertFrame

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4DeletionSelectedForeignOrchestration
import DGamma.CP5O19ResolvedOpeningRowSpike
import DGamma.CP5O20BeginObservationSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Transport the actual later opening's clean row and view backwards.
||| Its committed capabilities are preserved on that very resolved view.
public export
0 r260BeginInsertFrame : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (root, actor : name) ->
  (component : Component key value world error) -> (ambient : world) ->
  (rows : Registry name key value world error) ->
  {tag : RuleTag} -> {middle, last : SystemState name key value world error} ->
  ForeignInsertPlanView name key world error value nameEq keyEq root Root component ambient rows tag middle ->
  (opening : O20BeginObservation name key world error value nameEq keyEq actor middle last) ->
  Not (actor = root) ->
  (registryWellFormed {name} {key} {value} {world} {error} @{nameEq} @{keyEq} (MkSystemState ambient rows) = True) ->
  (CheckedEarlyApplication name key world error value nameEq keyEq (MkSystemState ambient rows) (LBegin actor) LBeginTag,
   resolveCommittedValues {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
     (dependencies (componentDependencies (beginObservedComponent opening))) (beginObservedView opening) (registry middle) =
   resolveCommittedValues {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
     (dependencies (componentDependencies (beginObservedComponent opening))) (beginObservedView opening) rows)
r260BeginInsertFrame {name} {key} {world} {error} {value} nameEq keyEq root actor component ambient rows
    (MkForeignInsertPlanView absent _) (MkO20BeginObservation reader parent table view found resolved _) distinct wellFormed =
  (o19BeginAtResolvedView nameEq keyEq actor ambient rows reader parent table view
    (trans (sym (lookupInsertOther @{nameEq} actor root distinct (freshFiber component Root) rows absent)) found)
    (trans (sym (resolveViewInactiveInsert nameEq keyEq (dependencies (componentDependencies reader))
      root component Root rows absent)) resolved) wellFormed,
   resolveCommittedValuesInactiveInsert nameEq keyEq (dependencies (componentDependencies reader)) view root component Root rows absent)
