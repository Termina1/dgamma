module DGamma.R260AlignedRootInsert

import DGamma.Calculus
import DGamma.CP4DeletionSelectedForeignOrchestration
import DGamma.Metatheory
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Invert the actual first checked edge of an aligned pair at its root cut.
public export
0 r260AlignedRootInsert : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (root : name) ->
  (component : Component key value world error) -> (ambient : world) ->
  (rows : Registry name key value world error) ->
  {middle, last : SystemState name key value world error} ->
  (left : Transition (MkSystemState ambient rows) middle) -> (right : Transition middle last) ->
  AlignedTransitions name key world error value nameEq keyEq (MoreTransitions left (MoreTransitions right NoTransitions)) ->
  transitionAction left = OInsert root Root component ->
  ForeignInsertPlanView name key world error value nameEq keyEq root Root component ambient rows (transitionTag left) middle
r260AlignedRootInsert nameEq keyEq root component ambient rows {middle} _ _
  (AlignedStep action tag checked _ _) label = case label of
    Refl => foreignInsertPlanView nameEq keyEq root Root component ambient rows tag middle
      (checkedActionProjects nameEq keyEq (OInsert root Root component) (MkSystemState ambient rows) middle tag checked)
