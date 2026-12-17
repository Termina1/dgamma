module DGamma.CP5L3R19ChosenRootGuards

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R18ChosenEndpoint
import DGamma.CP5L3R18ClosingRow
import DGamma.CP5L3R19ChosenConfluenceResult
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| A live root cannot use the changed-row scope. Retain the old root
||| fixed-point guards without requiring coupling on any changed child.
public export
0 l3r19ChosenRootGuards :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq left right} ->
  (result : L3R19ChosenConfluenceResult name key world error value protocol nameEq keyEq inputs) ->
  ( ((actor : name) -> (cell : Fiber name key value world error) ->
      lookupFiber @{nameEq} actor (registry endL) = Just cell -> fiberParent cell = Root ->
      renameForward (chosen (chosenControl result)) actor = actor),
    ((actor : name) -> (cell : Fiber name key value world error) ->
      lookupFiber @{nameEq} actor (registry endR) = Just cell -> fiberParent cell = Root ->
      renameBackward (chosen (chosenControl result)) actor = actor) )
l3r19ChosenRootGuards {inputs} result =
  ( \actor, root, found, isRoot => case forwardScope (chosenControl result) actor of
      Left same => trans same (leftLiveRootFixed (endpointRenaming inputs) actor root found isRoot)
      Right (row, _) => case trans (sym isRoot) (trans
        (cong fiberParent (justInjective (trans (sym found) (present row)))) (generated row)) of
          Refl impossible,
    \actor, root, found, isRoot => case backwardScope (chosenControl result) actor of
      Left same => trans same (rightLiveRootFixed (endpointRenaming inputs) actor root found isRoot)
      Right (row, _) => case trans (sym isRoot) (trans
        (cong fiberParent (justInjective (trans (sym found) (present row)))) (generated row)) of
          Refl impossible )
