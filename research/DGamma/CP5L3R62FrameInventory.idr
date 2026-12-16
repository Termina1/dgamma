module DGamma.CP5L3R62FrameInventory

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R60NeutralCheck
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Partition
import DGamma.CP5L3R61PrefixPlan
import DGamma.CP5L3R62ActorAt
import DGamma.CP5L3R62ForeignAt
import DGamma.CP5L3R62Inventory
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Lift an owner-only neutral transition. Foreign actors' physical rows
||| advance through the actual edge and all literal partitions stay fixed.
public export
0 l3r62FrameInventory :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, before, afterState, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (physical : Transitions first before) -> {letters : List (L3R61Forward whole)} ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  (0 checked : checkedApplyAction @{nameEq} @{keyEq} action before = Just (tag, afterState)) ->
  (0 remaining : Transitions afterState last) ->
  (0 split : appendTransitions physical (MoreTransitions (Fired nameEq keyEq action tag checked) remaining) = whole) ->
  (0 neutral : l3r60NeutralCheck (Fired {before} {afterState} nameEq keyEq action tag checked) = True) ->
  (0 frame : EffectStateRelated keyEq (projectEffectState @{nameEq} before) (projectEffectState @{nameEq} afterState)) ->
  (0 act : {selected : List (L3R61Forward whole)} -> L3R62ActorAt nameEq keyEq (actionOwner action) whole physical selected ->
    L3R62ActorAt nameEq keyEq (actionOwner action) whole
      (appendTransitions physical (MoreTransitions (Fired nameEq keyEq action tag checked) NoTransitions)) selected) ->
  L3R62Inventory nameEq keyEq whole physical letters ->
  L3R62Inventory nameEq keyEq whole (appendTransitions physical (MoreTransitions (Fired nameEq keyEq action tag checked) NoTransitions)) letters
l3r62FrameInventory nameEq keyEq {first} {before} {afterState} {last} {whole} physical {letters} action tag checked remaining split neutral frame act previous =
  MkL3R62Inventory (L3R61PrefixFrame nameEq keyEq whole (Fired nameEq keyEq action tag checked) remaining split neutral frame (prefixPlan previous)) readNext
  where
    0 readNext : (watching : name) -> (selected : List (L3R61Forward whole) ** rest : List (L3R61Forward whole) **
      (L3R61Partition watching letters selected rest, L3R62ActorAt nameEq keyEq watching whole
        (appendTransitions physical (MoreTransitions (Fired nameEq keyEq action tag checked) NoTransitions)) selected))
    readNext watching = case decEq @{nameEq} (actionOwner action) watching of
      Yes Refl => case actorInventory previous (actionOwner action) of
        (selected ** rest ** (partitioned, observed)) => (selected ** rest ** (partitioned, act observed))
      No distinct => case actorInventory previous watching of
        (selected ** rest ** (partitioned, observed)) => (selected ** rest ** (partitioned,
          l3r62ForeignAt nameEq keyEq watching physical action tag checked remaining split (\same => distinct (sym same)) observed))
