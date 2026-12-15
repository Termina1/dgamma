module DGamma.R274CountTouches

import Data.List
import DGamma.R274IncAt

%default total
%unbound_implicits off

||| Tally the listed crossings of one ORIGINAL occurrence on one side.
||| Positions are relative to that side's selected source block.
public export
r274CountTouches : (base : Nat) -> (side : (Nat, Nat) -> Nat) -> (origin : Nat) -> List (Nat, Nat) -> Nat
r274CountTouches base side origin [] = Z
r274CountTouches base side origin (pair :: rest) =
  r274IncAt origin (base + side pair) (r274CountTouches base side origin rest)
