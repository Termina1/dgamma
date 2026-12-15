module DGamma.CP5L3R14CrossedYieldCell

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R9CrossedEdgeReadback
import Decidable.Equality

%default total
%unbound_implicits off

||| Read only the live parent cell at one archived native cut. This does
||| not compute a proof-valued list of all the insertion obligations.
public export
0 l3r14CrossedYieldCell : Bool -> Nat -> Nat -> Maybe (Fiber Nat Void (const Unit) Unit Void)
l3r14CrossedYieldCell side site parent = case l3r9CrossedEdgeReadback side site of
  Nothing => Nothing
  Just (_, _, before, _) => lookupFiber @{the (DecEq Nat) %search} parent (registry before)
