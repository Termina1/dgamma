module DGamma.R237SegmentedGeometry

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R222SerialCheckedReplay
import DGamma.R222SerialReplayR214
import DGamma.R236NativeTape
import DGamma.R237SegmentedReplay
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Native alignment is stable under literal concatenation. The same
||| dictionaries remain in every Fired witness, including both endings.
public export
0 r237AlignedAppend : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {first, mid, end : SystemState name key value world error} ->
  {left : Transitions first mid} -> {right : Transitions mid end} ->
  AlignedTransitions name key world error value nameEq keyEq left ->
  AlignedTransitions name key world error value nameEq keyEq right ->
  AlignedTransitions name key world error value nameEq keyEq (appendTransitions left right)
r237AlignedAppend AlignedEnd aligned = aligned
r237AlignedAppend {right} (AlignedStep action tag equation tail rest) aligned =
  AlignedStep action tag equation (appendTransitions tail right) (r237AlignedAppend rest aligned)

||| Read actions in their actual concatenated order.
public export
0 r237NativeWordAppend : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, mid, end : SystemState name key value world error} ->
  (left : Transitions first mid) -> (right : Transitions mid end) ->
  macroNativeWord (appendTransitions left right) = macroNativeWord left ++ macroNativeWord right
r237NativeWordAppend NoTransitions right = Refl
r237NativeWordAppend (MoreTransitions (Fired _ _ action _ _) rest) right =
  cong (action ::) (r237NativeWordAppend rest right)
