module DGamma.CP5L3R15Cursor

import DGamma.Calculus
import DGamma.CP5L3R7CheckedWord
import Decidable.Equality

%default total
%unbound_implicits off

||| One birth-local cut in the original checked word. It owns the actual
||| source, actual remaining tape and exact checked-word evidence together.
||| No numeric position, rescanner, or reconstructed state is stored.
public export
record L3R15Cursor (nameEq : DecEq Nat) (keyEq : DecEq Void)
  (word : List (Action Nat Void (const Unit) Unit Void))
  (end : SystemState Nat Void (const Unit) Unit Void) where
  constructor MkL3R15Cursor
  cutState : SystemState Nat Void (const Unit) Unit Void
  cutTape : Transitions cutState end
  cutWord : L3R7CheckedWord nameEq keyEq word cutTape
