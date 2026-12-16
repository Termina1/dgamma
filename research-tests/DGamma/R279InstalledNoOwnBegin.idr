module DGamma.R279InstalledNoOwnBegin

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory

%default total
%unbound_implicits off

||| At the original strict body hit, InstalledTrace and the checked Begin
||| boundary would disagree about installation at the very same pre-state.
public export
0 r279InstalledNoOwnBegin :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner : name) ->
  {first, before, afterState, last : SystemState name key value world error} ->
  {body : Transitions first last} -> {edge : Transition before afterState} ->
  InstalledTrace name key world error value nameEq keyEq owner body -> OccursIn edge body ->
  Not (transitionAction edge = LBegin owner)
r279InstalledNoOwnBegin nameEq keyEq owner {before} {afterState}
  (InstalledStep action tag checked _ installed _) OccursHere same =
    uninhabited (trans (sym installed)
      (fst (snd (lBeginBoundary nameEq keyEq owner before afterState tag
        (replace {p = \requested => checkedApplyAction @{nameEq} @{keyEq} requested before = Just (tag, afterState)} same checked)))))
r279InstalledNoOwnBegin nameEq keyEq owner (InstalledStep _ _ _ _ _ later) (OccursLater there) same =
  r279InstalledNoOwnBegin nameEq keyEq owner later there same
