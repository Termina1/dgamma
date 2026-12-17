module DGamma.L2R82ConcatThroughSplice

import Data.List

%default total
%unbound_implicits off

||| Concatenate the outputs of the first n rows in a one-slot splice.
||| Preserve order and multiplicity, not merely membership or a set union.
export
0 concatThroughSplice : {row, out : Type} -> (left, right : row -> List out) ->
  (prior, later : List row) -> (from, to : row) -> (n : Nat) ->
  (0 same : (entry : row) -> left entry = right entry) -> (0 chosen : left from = right to) ->
  concatMap left (take n (prior ++ from :: later)) = concatMap right (take n (prior ++ to :: later))
concatThroughSplice {row} {out} left right prior later from to n same chosen = walk prior n []
  where
    0 final : (rows : List row) -> (count : Nat) -> (acc : List out) ->
      foldl (\earlier, entry => earlier ++ left entry) acc (take count rows) =
      foldl (\earlier, entry => earlier ++ right entry) acc (take count rows)
    final rows Z acc = Refl
    final [] (S count) acc = Refl
    final (x :: xs) (S count) acc = rewrite same x in final xs count (acc ++ right x)

    0 walk : (rows : List row) -> (count : Nat) -> (acc : List out) ->
      foldl (\earlier, entry => earlier ++ left entry) acc (take count (rows ++ from :: later)) =
      foldl (\earlier, entry => earlier ++ right entry) acc (take count (rows ++ to :: later))
    walk rows Z acc = Refl
    walk [] (S count) acc = rewrite chosen in final later count (acc ++ right to)
    walk (x :: xs) (S count) acc = rewrite same x in walk xs count (acc ++ right x)
