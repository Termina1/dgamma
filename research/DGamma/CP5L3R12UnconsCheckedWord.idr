module DGamma.CP5L3R12UnconsCheckedWord

import DGamma.Calculus
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R12CheckedHead
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 l3r12UnconsCheckedWord : {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {first, end : SystemState Nat Void (const Unit) Unit Void} ->
  {action : Action Nat Void (const Unit) Unit Void} -> {word : List (Action Nat Void (const Unit) Unit Void)} ->
  {tape : Transitions first end} -> L3R7CheckedWord nameEq keyEq (action :: word) tape ->
  L3R12CheckedHead nameEq keyEq action word tape
l3r12UnconsCheckedWord {nameEq} {keyEq} (L3R7CheckedNext {before} {middle} action tag checked later tail nativeTail) =
  L3R12Uncons (Fired {before} {afterState = middle} nameEq keyEq action tag checked) tail Refl nativeTail
