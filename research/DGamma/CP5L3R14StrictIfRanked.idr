module DGamma.CP5L3R14StrictIfRanked

import Data.Nat

%default total
%unbound_implicits off

public export
l3r14StrictIfRanked : Nat -> Maybe Nat -> Type
l3r14StrictIfRanked parent Nothing = ()
l3r14StrictIfRanked parent (Just child) = LT parent child
