module DGamma.R245GuardAtOriginalCell

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.CP5O20BeginObservationSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.R245BeginAfterForeignView
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce R244's original-terminal readiness at an aligned original cell.
||| The only resolution restriction is on the view actually read by the
||| later Begin, not a purported earlier success or destination.
public export
0 r245GuardAtOriginalCell :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner, actor : name) ->
  (before, cut, opened : SystemState name key value world error) ->
  (edge : Transition before cut) ->
  AlignedTransitions name key world error value nameEq keyEq (MoreTransitions edge NoTransitions) ->
  PaperActivationStep edge -> transitionActor edge = owner -> Not (actor = owner) ->
  (opening : O20BeginObservation name key world error value nameEq keyEq actor cut opened) ->
  registryWellFormed {name} {key} {value} {world} {error} @{nameEq} @{keyEq} before = True ->
  viewContains @{nameEq} owner (beginObservedView opening) = False ->
  (PaperActivationStep edge, transitionActor edge = owner,
    (early : SystemState name key value world error **
      checkedApplyAction @{nameEq} @{keyEq} (LBegin actor) before = Just (LBeginTag, early)))
r245GuardAtOriginalCell {name} {key} {world} {error} {value} nameEq keyEq owner actor before cut opened _
  (AlignedStep action tag checked _ AlignedEnd) paper owned distinct opening valid excludes =
  extract (r245BeginAfterForeignView nameEq keyEq actor before cut opened action tag checked
    (\same => distinct (trans same actionOwned)) opening valid
    (replace {p = \updater => viewContains @{nameEq} updater (beginObservedView opening) = False}
      (sym actionOwned) excludes))
  where
    0 actionOwned : actionOwner action = owner
    actionOwned = trans (sym (o19TransitionActorOwner (Fired {before} {afterState = cut} nameEq keyEq action tag checked))) owned

    0 extract : CheckedEarlyApplication name key world error value nameEq keyEq before (LBegin actor) LBeginTag ->
      (PaperActivationStep (Fired {before} {afterState = cut} nameEq keyEq action tag checked),
        transitionActor (Fired {before} {afterState = cut} nameEq keyEq action tag checked) = owner,
        (early : SystemState name key value world error **
          checkedApplyAction @{nameEq} @{keyEq} (LBegin actor) before = Just (LBeginTag, early)))
    extract ready = (paper, owned, (earlyApplicationFinal ready ** earlyApplicationChecked ready))
