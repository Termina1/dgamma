module DGamma.R287ControlBeforeBegin

import Decidable.Equality
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R264ControlRow
import DGamma.R278CheckedRemoveMissing
import DGamma.R278CheckedRetireKeepsRow
import DGamma.R287BeginUnavailable

%default total
%unbound_implicits off

||| On the original adjacent pair, a control cannot name the following
||| checked Begin's actor: Remove erased the row; Retire blocked Begin.
public export
0 r287ControlBeforeBegin :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> {controlled, owner : name} ->
  {expected : Parent name} -> {action : Action name key value world error} ->
  (control : O19LocalControl controlled action) ->
  {before, cut, next : SystemState name key value world error} -> {edge : Transition before cut} ->
  R264ControlRow nameEq keyEq expected controlled control edge ->
  BeginStep nameEq keyEq owner cut next -> Not (controlled = owner)
r287ControlBeforeBegin {name} {key} {world} {error} {value}
    nameEq keyEq {controlled} {owner} control {cut} {next} row opening alias =
  r287BeginUnavailable nameEq keyEq controlled
    (replace {p = \actor => BeginStep nameEq keyEq actor cut next} (sym alias) opening) (absence control row)
  where
    0 setsRetired : (fiber : Fiber name key value world error) -> retired (retireFiber fiber) = True
    setsRetired (MkFiber _ _ _ _ _) = Refl

    0 absence : {before : SystemState name key value world error} -> {otherEdge : Transition before cut} ->
      {request : Action name key value world error} -> (kind : O19LocalControl controlled request) ->
      (observed : R264ControlRow nameEq keyEq expected controlled kind otherEdge) ->
      Either (lookupFiber {name} {key} {value} {world} {error} @{nameEq} controlled (registry cut) = Nothing)
        (fiber : Fiber name key value world error **
          (lookupFiber {name} {key} {value} {world} {error} @{nameEq} controlled (registry cut) = Just fiber,
           retired fiber = True))
    absence LocalRemove observed = Left (r278CheckedRemoveMissing nameEq observed)
    absence LocalRetire observed = Right (retireFiber (controlFiber observed) **
      (fst (r278CheckedRetireKeepsRow nameEq observed), setsRetired (controlFiber observed)))
