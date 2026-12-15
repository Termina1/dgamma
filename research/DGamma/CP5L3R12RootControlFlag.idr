module DGamma.CP5L3R12RootControlFlag

import DGamma.Calculus

%default total
%unbound_implicits off

||| The proof-free observation needed at a retirement/removal cut. No
||| comparison of fibers, tables, transitions, or proof witnesses is used.
public export
l3r12RootControlFlag : Maybe (Parent Nat) -> Bool
l3r12RootControlFlag (Just Root) = True
l3r12RootControlFlag (Just (ChildOf _)) = False
l3r12RootControlFlag Nothing = False
