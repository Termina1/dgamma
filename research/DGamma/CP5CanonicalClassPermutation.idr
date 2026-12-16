module DGamma.CP5CanonicalClassPermutation

import DGamma.CP5CanonicalInterleavingDecode
import DGamma.Effects
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

private
0 classDecisionMatches : {g, a : Type} -> (eq : DecEq g) -> (classify : a -> g) -> (group : g) -> (x : a) ->
  classMember eq classify group x = True -> classify x = group
classDecisionMatches eq classify group x match with (decEq @{eq} (classify x) group)
  classDecisionMatches eq classify group x match | Yes same = same
  classDecisionMatches eq classify group x Refl | No _ impossible

private
0 classHits : {g, a : Type} -> (eq : DecEq g) -> (classify : a -> g) -> (group : g) -> (x : a) ->
  classify x = group -> classMember eq classify group x = True
classHits eq classify group x exact with (decEq @{eq} (classify x) group)
  classHits eq classify group x exact | Yes _ = Refl
  classHits eq classify group x exact | No different = void (different exact)

private
wordCons : {a : Type} -> Bool -> a -> List a -> List a
wordCons True x xs = x :: xs
wordCons False x xs = xs

private
record PicksFirstClass {g, a : Type} (eq : DecEq g) (classify : a -> g) (wanted : g) (pool : List a) where
  constructor MkPicksFirstClass
  pickedItem : a
  remaining : List a
  0 pickedClass : classify pickedItem = wanted
  0 moveToFront : Permutation pool (pickedItem :: remaining)
  0 picksWithinClass : (query : g) -> classWord eq classify query pool =
    wordCons (classMember eq classify query pickedItem) pickedItem (classWord eq classify query remaining)

private
0 classWordCons : {g, a : Type} -> (eq : DecEq g) -> (classify : a -> g) -> (query : g) -> (x : a) -> (xs : List a) ->
  classWord eq classify query (x :: xs) = wordCons (classMember eq classify query x) x (classWord eq classify query xs)
classWordCons eq classify query x xs with (classMember eq classify query x)
  classWordCons eq classify query x xs | True = Refl
  classWordCons eq classify query x xs | False = Refl

private
0 pickFirstClass : {g, a : Type} -> (eq : DecEq g) -> (classify : a -> g) -> (wanted : g) -> (pool : List a) ->
  Either (classWord eq classify wanted pool = []) (PicksFirstClass eq classify wanted pool)
pickFirstClass eq classify wanted [] = Left Refl
pickFirstClass {g} {a} eq classify wanted (head :: tail) = inspect (classMember eq classify wanted head) Refl
  where
    0 inspect : (present : Bool) -> classMember eq classify wanted head = present ->
      Either (classWord eq classify wanted (head :: tail) = []) (PicksFirstClass eq classify wanted (head :: tail))
    inspect True seen = Right (MkPicksFirstClass head tail (classDecisionMatches eq classify wanted head seen) PermutationDone
      (\query => classWordCons eq classify query head tail))
    inspect False missed = case pickFirstClass eq classify wanted tail of
      Left absent => Left (trans (classWordCons eq classify wanted head tail) (rewrite missed in absent))
      Right (MkPicksFirstClass picked remaining correct moved tracks) => Right (MkPicksFirstClass picked (head :: remaining) correct
        (permutationCompose (liftPermutation head moved) (PermutationStep SwapHere PermutationDone)) (equate picked remaining correct tracks missed))
      where
        0 equate : (picked : a) -> (remaining : List a) -> classify picked = wanted ->
          ((query : g) -> classWord eq classify query tail =
            wordCons (classMember eq classify query picked) picked (classWord eq classify query remaining)) ->
          classMember eq classify wanted head = False -> (query : g) ->
          classWord eq classify query (head :: tail) =
            wordCons (classMember eq classify query picked) picked (classWord eq classify query (head :: remaining))
        equate picked remaining certified read misses query = trans (classWordCons eq classify query head tail)
          (trans (cong (\word => wordCons (classMember eq classify query head) head word) (read query))
            (trans (commuteHead (classMember eq classify query head) Refl (classMember eq classify query picked) Refl)
              (cong (\word => wordCons (classMember eq classify query picked) picked word)
                (sym (classWordCons eq classify query head remaining)))))
          where
            0 commuteHead : (h : Bool) -> classMember eq classify query head = h -> (p : Bool) -> classMember eq classify query picked = p ->
              wordCons h head (wordCons p picked (classWord eq classify query remaining)) =
              wordCons p picked (wordCons h head (classWord eq classify query remaining))
            commuteHead False _ False _ = Refl
            commuteHead False _ True _ = Refl
            commuteHead True _ False _ = Refl
            commuteHead True h True p = void (absurd (trans (sym misses) (classHits eq classify wanted head
              (trans (classDecisionMatches eq classify query head h) (trans (sym (classDecisionMatches eq classify query picked p)) certified)))))

private
0 consInjFirst : {a : Type} -> {x, y : a} -> {xs, ys : List a} -> x :: xs = y :: ys -> x = y
consInjFirst Refl = Refl

private
0 consInjTail : {a : Type} -> {x, y : a} -> {xs, ys : List a} -> x :: xs = y :: ys -> xs = ys
consInjTail Refl = Refl

||| Equality of all typed class projections gives a genuine permutation of
||| the complete physical occurrence alphabet. No decidable equality on
||| native actions or their component closures is used.
export
0 permutationFromClassWords : {g, a : Type} -> (eq : DecEq g) -> (classify : a -> g) -> (left, right : List a) ->
  ((query : g) -> classWord eq classify query left = classWord eq classify query right) -> Permutation left right
permutationFromClassWords eq classify [] [] same = PermutationDone
permutationFromClassWords eq classify (head :: tail) [] same = void (bad
  (trans (sym (classWordCons eq classify (classify head) head tail)) (same (classify head))))
  where
    0 bad : (wordCons (classMember eq classify (classify head) head) head (classWord eq classify (classify head) tail)) = [] -> Void
    bad exact = absurd (trans (sym (cong (\kept => wordCons kept head (classWord eq classify (classify head) tail))
      (classHits eq classify (classify head) head Refl))) exact)
permutationFromClassWords {g} {a} eq classify pool (head :: rest) same = case pickFirstClass eq classify (classify head) pool of
  Left absent => void (absurd (trans (sym absent) (trans (same (classify head))
    (trans (classWordCons eq classify (classify head) head rest) (cong (\kept => wordCons kept head (classWord eq classify (classify head) rest))
      (classHits eq classify (classify head) head Refl))))))
  Right (MkPicksFirstClass picked rem chosen moved read) => finish picked rem chosen moved read
  where
    0 finish : (picked : a) -> (rem : List a) -> classify picked = classify head -> Permutation pool (picked :: rem) ->
      ((query : g) -> classWord eq classify query pool =
        wordCons (classMember eq classify query picked) picked (classWord eq classify query rem)) ->
      Permutation pool (head :: rest)
    finish picked rem chosen moved read = replace {p = \first => Permutation pool (first :: rest)} nameEq
      (permutationCompose moved (liftPermutation picked (permutationFromClassWords eq classify rem rest suffix)))
      where
        0 matchAt : (query : g) -> classMember eq classify query picked = classMember eq classify query head
        matchAt query = cong (\group => case decEq @{eq} group query of Yes _ => True; No _ => False) chosen

        0 suffix : (query : g) -> classWord eq classify query rem = classWord eq classify query rest
        suffix query = compare (classMember eq classify query head) Refl
          (trans (sym (read query)) (trans (same query) (classWordCons eq classify query head rest)))
          where
            0 compare : (test : Bool) -> classMember eq classify query head = test ->
              (wordCons (classMember eq classify query picked) picked (classWord eq classify query rem)) =
              (wordCons (classMember eq classify query head) head (classWord eq classify query rest)) ->
              classWord eq classify query rem = classWord eq classify query rest
            compare test exact relation = decide test
              (trans (sym (cong (\b => wordCons b picked (classWord eq classify query rem)) (trans (matchAt query) exact)))
                (trans relation (cong (\b => wordCons b head (classWord eq classify query rest)) exact)))
              where
                0 decide : (b : Bool) -> (wordCons b picked (classWord eq classify query rem)) =
                  (wordCons b head (classWord eq classify query rest)) ->
                  classWord eq classify query rem = classWord eq classify query rest
                decide False equality = equality
                decide True equality = consInjTail equality

        0 nameEq : picked = head
        nameEq = consInjFirst (trans (sym (cong (\b => wordCons b picked (classWord eq classify (classify head) rem))
              (classHits eq classify (classify head) picked chosen)))
          (trans (sym (read (classify head))) (trans (same (classify head))
            (trans (classWordCons eq classify (classify head) head rest)
              (cong (\b => wordCons b head (classWord eq classify (classify head) rest))
                (classHits eq classify (classify head) head Refl))))))
