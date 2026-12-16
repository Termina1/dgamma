module DGamma.CP5L3R14CrossedRankRows

%default total
%unbound_implicits off

public export
l3r14CrossedRankRows : List (List (Maybe Nat), Nat)
l3r14CrossedRankRows =
  [([Just 0, Just 1, Nothing], 0), ([Just 2, Nothing], 1), ([Nothing], 1), ([], 2)]
