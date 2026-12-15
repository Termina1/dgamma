module DGamma.CP5L3R29RemoveWord

import DGamma.Calculus

%default total
%unbound_implicits off

||| Syntactic restriction only: no checked execution is inferred from this.
public export
data L3R29RemoveWord : List (Action Nat Void (const Unit) Unit Void) -> Type where
  L3R29EmptyRemovals : L3R29RemoveWord []
  L3R29PrependRemove : {tail : List (Action Nat Void (const Unit) Unit Void)} ->
    (removed : Nat) -> L3R29RemoveWord tail -> L3R29RemoveWord (ORemove removed :: tail)
