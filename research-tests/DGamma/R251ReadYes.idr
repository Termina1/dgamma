module DGamma.R251ReadYes

import Decidable.Decidable

%default total
%unbound_implicits off

||| Consume a positive decidable guard without an unchecked extraction.
public export
0 r251ReadYes : {result : Type} -> (observed : Dec result) -> isYes observed = True -> result
r251ReadYes (Yes proved) positive = proved
r251ReadYes (No rejected) positive = case positive of Refl impossible
