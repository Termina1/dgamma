module DGamma.L2R82VectListAppend

import Data.List
import Data.Vect
import DGamma.L2R82VectListCons

%default total
%unbound_implicits off

||| Projection of a real vector splice, not a length/cast equality.
export
0 vectListAppend : {n, m : Nat} -> {item : Type} -> (xs : Vect n item) -> (ys : Vect m item) ->
  toList (xs ++ ys) = toList xs ++ toList ys
vectListAppend [] ys = Refl
vectListAppend (x :: xs) ys = trans (vectListCons x (xs ++ ys))
  (trans (cong (x ::) (vectListAppend xs ys)) (sym (cong (++ toList ys) (vectListCons x xs))))
