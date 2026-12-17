module DGamma.R265ControlBeforeRoot

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R247LocatedCheckedEquation
import DGamma.R264LocatedHead
import Decidable.Equality

%default total
%unbound_implicits off

||| The actual pending root insertion changes only its own row. Pull the
||| independently read foreign control row back to the early cut.
public export
0 r265ControlBeforeRoot : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (root, child : name) ->
  (component : Component key value world error) ->
  (first, middle : SystemState name key value world error) -> {final : SystemState name key value world error} ->
  (left : Transition first middle) -> (rest : Transitions middle final) ->
  AlignedTransitions name key world error value nameEq keyEq (MoreTransitions left rest) ->
  transitionAction left = OInsert root Root component -> Not (child = root) ->
  (row : Fiber name key value world error) ->
  lookupFiber @{nameEq} {name} {key} {value} {world} {error} child (registry middle) = Just row ->
  lookupFiber @{nameEq} {name} {key} {value} {world} {error} child (registry first) = Just row
r265ControlBeforeRoot nameEq keyEq root child component first middle left rest aligned rootLabel distinct row found =
  trans (sym (systemLocalUpdateForeign nameEq child root distinct first middle
    (applyActionLocalUpdate nameEq keyEq (OInsert root Root component) first middle (transitionTag left)
      (checkedActionProjects nameEq keyEq (OInsert root Root component) first middle (transitionTag left)
        (r247LocatedCheckedEquation nameEq keyEq aligned (r264LocatedHead left rest rootLabel)))))) found
