module DGamma.L2R80LookupOppositeHeads

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects

%default total
%unbound_implicits off

||| First-match lookup is insensitive to exchanging two distinct keys.
||| Observe the actual decider outputs; do not identify the ordered lists.
export
0 lookupOppositeHeads : {name, row : Type} -> (ne : DecEq name) ->
  (query, left, right : name) -> (a, b : row) -> (rows : List (Binding name (\_ => row))) ->
  (0 distinct : Not (left = right)) ->
  lookupEntries @{ne} query (Bind left a :: Bind right b :: rows) =
  lookupEntries @{ne} query (Bind right b :: Bind left a :: rows)
lookupOppositeHeads ne query left right a b rows distinct =
  observe (decEq @{ne} query left) (decEq @{ne} query right) Refl Refl
  where
    0 hit : (at : name) -> (payload : row) -> (tail : List (Binding name (\_ => row))) ->
      (same : query = at) -> (0 read : decEq @{ne} query at = Yes same) ->
      lookupEntries @{ne} query (Bind at payload :: tail) = Just payload
    hit at payload tail same read = case same of
      Refl => rewrite read in Refl

    0 miss : (at : name) -> (payload : row) -> (tail : List (Binding name (\_ => row))) ->
      (different : Not (query = at)) -> (0 read : decEq @{ne} query at = No different) ->
      lookupEntries @{ne} query (Bind at payload :: tail) = lookupEntries @{ne} query tail
    miss at payload tail different read = rewrite read in Refl

    0 observe : (toLeft : Dec (query = left)) -> (toRight : Dec (query = right)) ->
      (0 atLeft : decEq @{ne} query left = toLeft) -> (0 atRight : decEq @{ne} query right = toRight) ->
      lookupEntries @{ne} query (Bind left a :: Bind right b :: rows) =
      lookupEntries @{ne} query (Bind right b :: Bind left a :: rows)
    observe (Yes eqLeft) (Yes eqRight) atLeft atRight = absurd (distinct (trans (sym eqLeft) eqRight))
    observe (Yes eqLeft) (No notRight) atLeft atRight =
      trans (hit left a (Bind right b :: rows) eqLeft atLeft)
        (sym (trans (miss right b (Bind left a :: rows) notRight atRight) (hit left a rows eqLeft atLeft)))
    observe (No notLeft) (Yes eqRight) atLeft atRight =
      trans (trans (miss left a (Bind right b :: rows) notLeft atLeft) (hit right b rows eqRight atRight))
        (sym (hit right b (Bind left a :: rows) eqRight atRight))
    observe (No notLeft) (No notRight) atLeft atRight =
      trans (trans (miss left a (Bind right b :: rows) notLeft atLeft) (miss right b rows notRight atRight))
        (sym (trans (miss right b (Bind left a :: rows) notRight atRight) (miss left a rows notLeft atLeft)))
