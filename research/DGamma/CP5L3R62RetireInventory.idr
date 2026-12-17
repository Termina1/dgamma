module DGamma.CP5L3R62RetireInventory

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48CheckedRetireLookup
import DGamma.CP5L3R51RetireProjection
import DGamma.CP5L3R56ForeignPath
import DGamma.CP5L3R60NeutralCheck
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R62ActorAt
import DGamma.CP5L3R62CarryInstalled
import DGamma.CP5L3R62FrameInventory
import DGamma.CP5L3R62Inventory
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Retire frames effects even for an installed owner. Update only its
||| literal retirement bit; no control occurrence becomes an iterator.
public export
0 l3r62RetireInventory :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, before, afterState, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (physical : Transitions first before) -> {letters : List (L3R61Forward whole)} ->
  (tag : RuleTag) -> (0 checked : checkedApplyAction @{nameEq} @{keyEq} (ORetire actor) before = Just (tag, afterState)) ->
  (0 remaining : Transitions afterState last) ->
  (0 split : appendTransitions physical (MoreTransitions (Fired nameEq keyEq (ORetire actor) tag checked) remaining) = whole) ->
  L3R62Inventory nameEq keyEq whole physical letters ->
  L3R62Inventory nameEq keyEq whole
    (appendTransitions physical (MoreTransitions (Fired nameEq keyEq (ORetire actor) tag checked) NoTransitions)) letters
l3r62RetireInventory nameEq keyEq actor {first} {before} {afterState} {last} {whole} physical tag checked remaining split previous =
  l3r62FrameInventory nameEq keyEq physical (ORetire actor) tag checked remaining split Refl related own previous
  where
    0 related : EffectStateRelated keyEq (projectEffectState @{nameEq} before) (projectEffectState @{nameEq} afterState)
    related = l3r51RetireProjection nameEq keyEq actor tag before afterState checked

    0 own : {selected : List (L3R61Forward whole)} -> L3R62ActorAt nameEq keyEq actor whole physical selected ->
      L3R62ActorAt nameEq keyEq actor whole
        (appendTransitions physical (MoreTransitions (Fired nameEq keyEq (ORetire actor) tag checked) NoTransitions)) selected
    own (L3R62Off _ _ _ _ _ absent) = case installationEvolutionStep nameEq keyEq actor (ORetire actor) tag before afterState checked of
      RemainedUninstalled _ next => L3R62Off nameEq keyEq actor whole _ next
      RemainedInstalled wasInstalled _ => absurd (trans (sym absent) wasInstalled)
    own (L3R62On _ _ _ _ _ {component} {parent} {bit} {table} {life} found program stamp block) =
      l3r62CarryInstalled stamp block (ORetire actor) tag checked
        (l3r48CheckedRetireLookup nameEq keyEq actor before afterState tag (MkFiber component parent bit table life) found checked)
        program (L3R56Bridge related L3R56Stay)
