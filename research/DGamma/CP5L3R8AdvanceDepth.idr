module DGamma.CP5L3R8AdvanceDepth

import DGamma.Calculus

%default total
%unbound_implicits off

||| Only a successful L-Iter increments the number of callback heads
||| consumed while that activation stays Reloading.
public export
l3r8AdvanceDepth : RuleTag -> Nat -> Nat
l3r8AdvanceDepth LIterTag depth = S depth
l3r8AdvanceDepth _ depth = depth
