module DGamma.R274CountNoTouches

import Data.List
import Data.List.Elem
import DGamma.R274CountTouches
import DGamma.R274IncAt
import DGamma.R274IncAtFacts

%default total
%unbound_implicits off

public export
0 r274CountNoTouches : (base : Nat) -> (side : (Nat, Nat) -> Nat) -> (origin : Nat) -> (pairs : List (Nat, Nat)) ->
  ((pair : (Nat, Nat)) -> Elem pair pairs -> Not (origin = base + side pair)) ->
  r274CountTouches base side origin pairs = Z
r274CountNoTouches base side origin [] denied = Refl
r274CountNoTouches base side origin (pair :: rest) denied =
  trans (snd (r274IncAtFacts origin (base + side pair) (r274CountTouches base side origin rest)) (denied pair Here))
    (r274CountNoTouches base side origin rest (\item, member => denied item (There member)))
