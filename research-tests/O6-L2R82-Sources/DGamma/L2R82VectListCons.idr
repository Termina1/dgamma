module DGamma.L2R82VectListCons

import Data.List
import Data.Vect

%default total
%unbound_implicits off

||| Expose the cons equation of Vect's accumulator-based Foldable instance.
export
0 vectListCons : {n : Nat} -> {item : Type} -> (x : item) -> (xs : Vect n item) ->
  toList (x :: xs) = x :: toList xs
vectListCons {item} x xs = natural xs (x ::)
  where
    0 natural : {k : Nat} -> (ys : Vect k item) -> (acc : List item -> List item) ->
      foldrImpl (::) [] acc ys = acc (foldrImpl (::) [] id ys)
    natural [] acc = Refl
    natural (y :: ys) acc = trans (natural ys (acc . (y ::))) (sym (cong acc (natural ys (y ::))))
