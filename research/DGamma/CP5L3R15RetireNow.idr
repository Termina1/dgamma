module DGamma.CP5L3R15RetireNow

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R15Cursor
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 l3r15RetireNow : {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {word : List (Action Nat Void (const Unit) Unit Void)} ->
  {end : SystemState Nat Void (const Unit) Unit Void} -> (parent, child : Nat) ->
  (cursor : L3R15Cursor nameEq keyEq (ORetire child :: word) end) ->
  ChildRetiresBeforeRecovery parent child (cutTape cursor)
l3r15RetireNow {nameEq} {keyEq} parent child
  (MkL3R15Cursor before _ (L3R7CheckedNext {middle} _ tag checked _ tail _)) =
    ChildRetiresNow (Fired {before} {afterState = middle} nameEq keyEq (ORetire child) tag checked) tail Refl
