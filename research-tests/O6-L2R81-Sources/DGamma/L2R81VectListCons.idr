module DGamma.L2R81VectListCons

import Data.List
import Data.Vect

%default total
%unbound_implicits off

||| Expose the actual Foldable conversion's selected coordinate prefix.
export
0 vectListCons : {a : Type} -> {n : Nat} -> (x : a) -> (xs : Vect n a) ->
  toList (x :: xs) = x :: toList xs
vectListCons x [] = Refl
vectListCons x (y :: ys) = sym (foldrImplGoLemma y ys (::) [] (x ::))
