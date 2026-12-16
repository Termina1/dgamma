module DGamma.L2R108LateRootGuards

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R72CheckedInsertTag
import DGamma.L2R85CheckedInsertGuards
import DGamma.L2R108NativeDecisions

%default total
%unbound_implicits off

||| Read late Root absence and provisions from the supplied successful edge.
export
0 lateRootGuards : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 a, b : SystemState name key value world error} ->
  (root : name) -> (moving : Component key value world error) -> (edge : Transition a b) ->
  (0 label : transitionAction edge = OInsert root Root moving) ->
  (lookupFiber @{fst (nativeDecisions edge)} {name} {key} {world} {error} {value} root (registry a) = Nothing,
   rootDeclaredProvisionsFree name key world error value (snd (nativeDecisions edge)) moving a = True)
lateRootGuards {a} {b} root moving (Fired ne ke op tag checked) label =
  checkedInsertGuards ne ke root Root moving a b
    (replace {p = \rule => checkedApplyAction @{ne} @{ke} (OInsert root Root moving) a = Just (rule, b)}
      (checkedInsertTag ne ke root Root moving a b tag aligned) aligned)
  where
    0 aligned : checkedApplyAction @{ne} @{ke} (OInsert root Root moving) a = Just (tag, b)
    aligned = replace {p = \action => checkedApplyAction @{ne} @{ke} action a = Just (tag, b)} label checked
