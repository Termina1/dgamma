module DGamma.CP5L3R15CursorTag

import DGamma.Calculus
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R15Cursor
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the already checked native rule tag, not a tag guessed from action.
public export
0 l3r15CursorTag : {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {action : Action Nat Void (const Unit) Unit Void} ->
  {word : List (Action Nat Void (const Unit) Unit Void)} ->
  {end : SystemState Nat Void (const Unit) Unit Void} -> L3R15Cursor nameEq keyEq (action :: word) end -> RuleTag
l3r15CursorTag (MkL3R15Cursor _ _ (L3R7CheckedNext _ tag _ _ _ _)) = tag
