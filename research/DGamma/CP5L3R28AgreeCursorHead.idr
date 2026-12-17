module DGamma.CP5L3R28AgreeCursorHead

import DGamma.Calculus
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15CursorTag
import DGamma.CP5L3R15PopCursor
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Same checked action at equal source states and the very same two
||| dictionary indices yields equal next states and tags, not equal tapes.
public export
0 l3r28AgreeCursorHead : {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {op : Action Nat Void (const Unit) Unit Void} ->
  {oldWord, newWord : List (Action Nat Void (const Unit) Unit Void)} ->
  {oldEnd, newEnd : SystemState Nat Void (const Unit) Unit Void} ->
  (old : L3R15Cursor nameEq keyEq (op :: oldWord) oldEnd) ->
  (new : L3R15Cursor nameEq keyEq (op :: newWord) newEnd) ->
  cutState old = cutState new ->
  (cutState (l3r15PopCursor old) = cutState (l3r15PopCursor new),
   l3r15CursorTag old = l3r15CursorTag new)
l3r28AgreeCursorHead
  (MkL3R15Cursor _ _ (L3R7CheckedNext _ _ oldChecked _ _ _))
  (MkL3R15Cursor _ _ (L3R7CheckedNext _ _ newChecked _ _ _)) Refl =
  ( cong Builtin.snd (justInjective (trans (sym oldChecked) newChecked)),
    cong Builtin.fst (justInjective (trans (sym oldChecked) newChecked)))
