module DGamma.CP5L3R36ExactOriginalTape

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R15Cursor
import Decidable.Equality

%default total
%unbound_implicits off

||| Use a native cursor only through the exact state/tape equation it
||| supplies. Equal endpoint states by themselves would not suffice.
public export
0 l3r36ExactOriginalTape :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {word : List (Action Nat Void (const Unit) Unit Void)} ->
  {first, end : SystemState Nat Void (const Unit) Unit Void} ->
  {tape : Transitions first end} ->
  (origin : L3R15Cursor nameEq keyEq word end) ->
  (the (start : SystemState Nat Void (const Unit) Unit Void ** Transitions start end)
    (cutState origin ** cutTape origin)) = (first ** tape) ->
  (view : (start : SystemState Nat Void (const Unit) Unit Void) -> Transitions start end -> Type) ->
  view (cutState origin) (cutTape origin) -> view first tape
l3r36ExactOriginalTape origin exact view witness =
  replace {p = \reached => view (DPair.fst reached) (DPair.snd reached)} exact witness
