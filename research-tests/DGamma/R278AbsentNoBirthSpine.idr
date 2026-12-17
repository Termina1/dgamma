module DGamma.R278AbsentNoBirthSpine

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP5RawClosingRankSpike

%default total
%unbound_implicits off

||| Absence persists along the real aligned suffix if no edge is a birth
||| of the selected name. A foreign checked update preserves its lookup;
||| an own checked action at an absent owner would have to be an Insert.
public export
0 r278AbsentNoBirthSpine :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) ->
  {first, last : SystemState name key value world error} -> (trace : Transitions first last) ->
  AlignedTransitions name key world error value nameEq keyEq trace ->
  ({before, afterState : SystemState name key value world error} ->
    (edge : Transition before afterState) -> OccursIn edge trace -> (parent : Parent name) ->
    (component : Component key value world error) -> Not (transitionAction edge = OInsert selected parent component)) ->
  lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected (registry first) = Nothing ->
  lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected (registry last) = Nothing
r278AbsentNoBirthSpine nameEq keyEq selected _ AlignedEnd noBirth absent = absent
r278AbsentNoBirthSpine {name} {key} {world} {error} {value} {first} nameEq keyEq selected _
  (AlignedStep {middle} action tag checked rest tail) noBirth absent =
    case decEq @{nameEq} selected (actionOwner action) of
      No other => r278AbsentNoBirthSpine nameEq keyEq selected rest tail (\edge, there => noBirth edge (OccursLater there))
        (trans (systemLocalUpdateForeign nameEq selected (actionOwner action) other first middle
          (applyActionLocalUpdate nameEq keyEq action first middle tag
            (checkedActionProjects nameEq keyEq action first middle tag checked))) absent)
      Yes own => case rawAbsentOwnerInsertion name key world error value nameEq keyEq action first middle tag
          (checkedActionProjects nameEq keyEq action first middle tag checked)
          (trans (cong (\owner => lookupFiber @{nameEq} owner (registry first)) (sym own)) absent) of
        (parent ** component ** inserted) => void
          (noBirth (Fired nameEq keyEq action tag checked) OccursHere parent component
            (trans inserted (cong (\owner => OInsert owner parent component) (sym own))))
