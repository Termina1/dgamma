module DGamma.L2R91FixedTableLookupDecision

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects

%default total
%unbound_implicits off

||| Two decisions on the very same entries produce the same dependent
||| lookup. Neither a dictionary nor two registry objects are equated.
export
0 fixedTableLookupDecision : {key : Type} -> {value : key -> Type} ->
  (left, right : DecEq key) -> (wanted : key) -> (entries : List (Binding key value)) ->
  lookupEntries @{left} wanted entries = lookupEntries @{right} wanted entries
fixedTableLookupDecision left right wanted [] = Refl
fixedTableLookupDecision {key} {value} left right wanted (Bind found row :: rest) =
  consume found row (decEq @{left} wanted found) (decEq @{right} wanted found) Refl Refl
  where
    0 consume : (head : key) -> (atHead : value head) -> (l, r : Dec (wanted = head)) ->
      (0 readL : decEq @{left} wanted head = l) -> (0 readR : decEq @{right} wanted head = r) ->
      lookupEntries @{left} wanted (Bind head atHead :: rest) =
      lookupEntries @{right} wanted (Bind head atHead :: rest)
    consume _ _ (Yes Refl) (Yes Refl) readL readR = rewrite readL in rewrite readR in Refl
    consume _ _ (Yes same) (No diff) _ _ = void (diff same)
    consume _ _ (No diff) (Yes same) _ _ = void (diff same)
    consume _ _ (No _) (No _) readL readR = rewrite readL in rewrite readR in
      fixedTableLookupDecision left right wanted rest
