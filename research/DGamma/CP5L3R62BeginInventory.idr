module DGamma.CP5L3R62BeginInventory

import DGamma.Calculus
import DGamma.CP5L3R56BeginProjection
import DGamma.CP5L3R60NeutralCheck
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R62BeginOwn
import DGamma.CP5L3R62FrameInventory
import DGamma.CP5L3R62Inventory
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce a neutral plan edge and start exactly its owner's episode.
public export
0 l3r62BeginInventory :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, before, afterState, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (physical : Transitions first before) -> {letters : List (L3R61Forward whole)} ->
  (0 checked : checkedApplyAction @{nameEq} @{keyEq} (LBegin actor) before = Just (LBeginTag, afterState)) ->
  (0 remaining : Transitions afterState last) ->
  (0 split : appendTransitions physical (MoreTransitions (Fired nameEq keyEq (LBegin actor) LBeginTag checked) remaining) = whole) ->
  L3R62Inventory nameEq keyEq whole physical letters ->
  L3R62Inventory nameEq keyEq whole
    (appendTransitions physical (MoreTransitions (Fired nameEq keyEq (LBegin actor) LBeginTag checked) NoTransitions)) letters
l3r62BeginInventory nameEq keyEq actor physical checked remaining split previous =
  l3r62FrameInventory nameEq keyEq physical (LBegin actor) LBeginTag checked remaining split Refl
    (l3r56BeginProjection nameEq keyEq actor (MkBeginStep checked))
    (l3r62BeginOwn nameEq keyEq actor physical checked remaining split) previous
