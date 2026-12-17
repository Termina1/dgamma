module DGamma.CP5L3R62CloseInventory

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Partition
import DGamma.CP5L3R61PrefixPlan
import DGamma.CP5L3R62ActorAt
import DGamma.CP5L3R62CloseOwn
import DGamma.CP5L3R62EraseOwn
import DGamma.CP5L3R62ForeignEraseAt
import DGamma.CP5L3R62Inventory
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce the next physical plan and the complete all-actor inventory
||| after one real Unload. For every other actor, retain its literal
||| selected subword, even when its episode overlaps this close.
public export
0 l3r62CloseInventory :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (closing : name) ->
  {first, before, afterState, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (physical : Transitions first before) -> {letters : List (L3R61Forward whole)} ->
  (0 checked : checkedApplyAction @{nameEq} @{keyEq} (LUnload closing) before = Just (LUnloadTag, afterState)) ->
  (0 remaining : Transitions afterState last) ->
  (0 split : appendTransitions physical (MoreTransitions (Fired nameEq keyEq (LUnload closing) LUnloadTag checked) remaining) = whole) ->
  L3R62Inventory nameEq keyEq whole physical letters ->
  (closed : List (L3R61Forward whole) ** retained : List (L3R61Forward whole) **
    (L3R61Partition closing letters closed retained,
     L3R62Inventory nameEq keyEq whole
       (appendTransitions physical (MoreTransitions (Fired nameEq keyEq (LUnload closing) LUnloadTag checked) NoTransitions)) retained))
l3r62CloseInventory nameEq keyEq closing {first} {before} {afterState} {last} {whole} physical {letters} checked remaining split previous =
  case actorInventory previous closing of
    (selected ** complement ** (partitioned, owner)) =>
      case l3r62CloseOwn nameEq keyEq closing physical checked remaining split (prefixPlan previous) partitioned owner of
        (nextPlan, reset) => (selected ** complement ** (partitioned, MkL3R62Inventory nextPlan (readNext partitioned reset)))
  where
    0 next : Transitions first afterState
    next = appendTransitions physical (MoreTransitions (Fired nameEq keyEq (LUnload closing) LUnloadTag checked) NoTransitions)

    0 readNext : {closed, retained : List (L3R61Forward whole)} ->
      L3R61Partition closing letters closed retained -> L3R62ActorAt nameEq keyEq closing whole next [] ->
      (watching : name) -> (selected : List (L3R61Forward whole) ** rest : List (L3R61Forward whole) **
        (L3R61Partition watching retained selected rest, L3R62ActorAt nameEq keyEq watching whole next selected))
    readNext {retained} erased reset watching = case decEq @{nameEq} closing watching of
      Yes Refl => ([] ** retained ** (l3r62EraseOwn erased, reset))
      No distinct => case actorInventory previous watching of
        (selected ** rest ** (watches, observed)) =>
          case l3r62ForeignEraseAt nameEq keyEq closing watching physical checked remaining split distinct erased watches observed of
            (newRest ** (readback, advanced)) => (selected ** newRest ** (readback, advanced))
