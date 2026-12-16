module DGamma.CP5L3R62RecoverClosePair

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R61FoldPrefixPlan
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Partition
import DGamma.CP5L3R61Run
import DGamma.CP5L3R62ClosePair
import DGamma.CP5L3R62Inventory
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Apply R61 recovery to the extension produced by two real closes. Only
||| the final retained projection is replayed; its image is related to the
||| actual post-close cut. This does not claim a new physical residual tape.
public export
0 l3r62RecoverClosePair :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (left, right : name) -> (0 distinct : Not (left = right)) ->
  {first, before, middle, afterState, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (physical : Transitions first before) -> {letters : List (L3R61Forward whole)} ->
  (0 firstClose : checkedApplyAction @{nameEq} @{keyEq} (LUnload left) before = Just (LUnloadTag, middle)) ->
  (0 secondClose : checkedApplyAction @{nameEq} @{keyEq} (LUnload right) middle = Just (LUnloadTag, afterState)) ->
  (0 suffix : Transitions afterState last) ->
  (0 split : appendTransitions physical (MoreTransitions (Fired nameEq keyEq (LUnload left) LUnloadTag firstClose)
    (MoreTransitions (Fired nameEq keyEq (LUnload right) LUnloadTag secondClose) suffix)) = whole) ->
  (0 empty : bindings (registry first) = []) -> AlignedTransitions name key world error value nameEq keyEq whole ->
  TraceIndependent name key world error value keyEq whole -> L3R62Inventory nameEq keyEq whole physical letters ->
  (leftWord : List (L3R61Forward whole) ** rightWord : List (L3R61Forward whole) **
   midWord : List (L3R61Forward whole) ** finalWord : List (L3R61Forward whole) ** rightOthers : List (L3R61Forward whole) **
   image : EffectState name key value world **
    (L3R61Partition left letters leftWord midWord,
     L3R61Partition right letters rightWord rightOthers,
     L3R61Partition right midWord rightWord finalWord,
     L3R61Run whole finalWord (projectEffectState @{nameEq} first) image,
     EffectStateRelated keyEq image (projectEffectState @{nameEq} afterState)))
l3r62RecoverClosePair nameEq keyEq left right distinct physical firstClose secondClose suffix split empty aligned independent previous =
  case l3r62ClosePair nameEq keyEq left right distinct physical firstClose secondClose suffix split previous of
    (leftWord ** rightWord ** midWord ** finalWord ** rightOthers ** (leftPart, initialRight, laterRight, next)) =>
      case l3r61FoldPrefixPlan empty aligned independent (prefixPlan next) of
        (image ** (runs, related)) => (leftWord ** rightWord ** midWord ** finalWord ** rightOthers ** image **
          (leftPart, initialRight, laterRight, runs, related))
