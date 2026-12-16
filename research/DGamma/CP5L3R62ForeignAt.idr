module DGamma.CP5L3R62ForeignAt

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R48CheckedForeignLookup
import DGamma.CP5L3R51OccursAfterAppend
import DGamma.CP5L3R56PhysicalForeignPath
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R62ActorAt
import DGamma.CP5L3R62CarryInstalled
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow a single intervening physical edge, including another actor's
||| Unload. The entire actor row and selected word are preserved. The
||| transfer comes from this exact occurrence, not a general path premise.
public export
0 l3r62ForeignAt :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, before, afterState, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (physical : Transitions first before) -> {selected : List (L3R61Forward whole)} ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  (0 checked : checkedApplyAction @{nameEq} @{keyEq} action before = Just (tag, afterState)) ->
  (0 remaining : Transitions afterState last) ->
  (0 split : appendTransitions physical (MoreTransitions (Fired nameEq keyEq action tag checked) remaining) = whole) ->
  (0 distinct : Not (actor = actionOwner action)) -> L3R62ActorAt nameEq keyEq actor whole physical selected ->
  L3R62ActorAt nameEq keyEq actor whole (appendTransitions physical (MoreTransitions (Fired nameEq keyEq action tag checked) NoTransitions)) selected
l3r62ForeignAt nameEq keyEq actor {before} {afterState} {whole} physical action tag checked remaining split distinct
    (L3R62Off _ _ _ _ _ absent) =
  L3R62Off nameEq keyEq actor whole _ (trans (sym (foreignInstalledStable nameEq keyEq actor action distinct before afterState tag
    (checkedActionProjects nameEq keyEq action before afterState tag checked))) absent)
l3r62ForeignAt nameEq keyEq actor {before} {afterState} {whole} physical action tag checked remaining split distinct
    (L3R62On _ _ _ _ _ found program stamp block) =
  l3r62CarryInstalled stamp block action tag checked
    (trans (l3r48CheckedForeignLookup nameEq keyEq actor before afterState action tag checked distinct) found) program
    (l3r56PhysicalForeignPath nameEq keyEq actor edge occurrence distinct)
  where
    0 edge : Transition before afterState
    edge = Fired nameEq keyEq action tag checked

    0 occurrence : OccursIn edge whole
    occurrence = replace {p = OccursIn edge} split (l3r51OccursAfterAppend physical (MoreTransitions edge remaining) OccursHere)
