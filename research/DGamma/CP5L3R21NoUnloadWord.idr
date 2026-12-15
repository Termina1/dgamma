module DGamma.CP5L3R21NoUnloadWord

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import Data.List.Quantifiers
import Decidable.Equality

%default total
%unbound_implicits off

||| Lift explicit exclusions on the exact checked word to CP3's native
||| no-closing-parent condition on the very same suffix tape.
public export
0 l3r21NoUnloadWord :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {word : List (Action Nat Void (const Unit) Unit Void)} ->
  {first, end : SystemState Nat Void (const Unit) Unit Void} -> {tape : Transitions first end} ->
  (parent : Nat) -> L3R7CheckedWord nameEq keyEq word tape ->
  All (\action => Not (action = LUnload parent)) word -> NoParentUnload parent tape
l3r21NoUnloadWord parent L3R7CheckedEnd [] = NoParentUnloadEnd
l3r21NoUnloadWord {nameEq} {keyEq} parent (L3R7CheckedNext action tag checked _ tail native) (no :: rest) =
  NoParentUnloadStep (Fired nameEq keyEq action tag checked) tail no (l3r21NoUnloadWord parent native rest)
