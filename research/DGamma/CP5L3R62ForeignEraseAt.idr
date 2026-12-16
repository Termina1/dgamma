module DGamma.CP5L3R62ForeignEraseAt

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Partition
import DGamma.CP5L3R62ActorAt
import DGamma.CP5L3R62EraseForeign
import DGamma.CP5L3R62ForeignAt
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Cross an actual other actor's Unload while its subword is erased. The
||| observing actor's block, row, and new partition still share one exact
||| selected word, with no regrouping or equality of dependent witnesses.
public export
0 l3r62ForeignEraseAt :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (closing, watching : name) ->
  {first, before, afterState, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (physical : Transitions first before) -> {letters, closed, retained, selected, others : List (L3R61Forward whole)} ->
  (0 checked : checkedApplyAction @{nameEq} @{keyEq} (LUnload closing) before = Just (LUnloadTag, afterState)) ->
  (0 remaining : Transitions afterState last) ->
  (0 split : appendTransitions physical (MoreTransitions (Fired nameEq keyEq (LUnload closing) LUnloadTag checked) remaining) = whole) ->
  (0 distinct : Not (closing = watching)) ->
  L3R61Partition closing letters closed retained -> L3R61Partition watching letters selected others ->
  L3R62ActorAt nameEq keyEq watching whole physical selected ->
  (newOthers : List (L3R61Forward whole) **
    (L3R61Partition watching retained selected newOthers,
     L3R62ActorAt nameEq keyEq watching whole
       (appendTransitions physical (MoreTransitions (Fired nameEq keyEq (LUnload closing) LUnloadTag checked) NoTransitions)) selected))
l3r62ForeignEraseAt nameEq keyEq closing watching physical checked remaining split distinct erases watches observed =
  case l3r62EraseForeign distinct erases watches of
    (newOthers ** readback) => (newOthers ** (readback,
      l3r62ForeignAt nameEq keyEq watching physical (LUnload closing) LUnloadTag checked remaining split
        (\same => distinct (sym same)) observed))
