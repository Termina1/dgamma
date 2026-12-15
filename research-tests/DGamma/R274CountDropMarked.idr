module DGamma.R274CountDropMarked

import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.R274CountTouches
import DGamma.R274IncAt
import DGamma.R274IncAtFacts

%default total
%unbound_implicits off

public export
0 r274CountDropMarked : (base : Nat) -> (side : (Nat, Nat) -> Nat) -> (origin : Nat) ->
  {chosen : (Nat, Nat)} -> (xs : List (Nat, Nat)) -> (slot : Elem chosen xs) ->
  origin = base + side chosen ->
  r274CountTouches base side origin xs = S (r274CountTouches base side origin (dropElem xs slot))
r274CountDropMarked base side origin (head :: rest) Here exact =
  fst (r274IncAtFacts origin (base + side head) (r274CountTouches base side origin rest)) exact
r274CountDropMarked base side origin (head :: rest) (There slot) exact =
  trans (cong (r274IncAt origin (base + side head)) (r274CountDropMarked base side origin rest slot exact))
    (commute (r274CountTouches base side origin (dropElem rest slot)))
  where
    0 commute : (count : Nat) -> r274IncAt origin (base + side head) (S count) = S (r274IncAt origin (base + side head) count)
    commute count = case decEq @{the (DecEq Nat) %search} origin (base + side head) of
      Yes same => trans (fst (r274IncAtFacts origin (base + side head) (S count)) same)
        (cong S (sym (fst (r274IncAtFacts origin (base + side head) count) same)))
      No different => trans (snd (r274IncAtFacts origin (base + side head) (S count)) different)
        (cong S (sym (snd (r274IncAtFacts origin (base + side head) count) different)))
