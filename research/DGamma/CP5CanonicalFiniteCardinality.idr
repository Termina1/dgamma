module DGamma.CP5CanonicalFiniteCardinality

import DGamma.Coeffects
import Data.List.Elem
import Data.Nat

%default total
%unbound_implicits off

private
0 removePosition : {a : Type} -> (x : a) -> (xs : List a) -> (at : Elem x xs) -> UniqueKeys xs ->
  (rest : List a ** (UniqueKeys rest, length xs = S (length rest),
    (item : a) -> (Elem item rest -> Elem item xs, (Not (item = x), Elem item xs) -> Elem item rest)))
removePosition x [] none unique = void (uninhabited none)
removePosition x (x :: tail) Here (UniqueCons fresh unique) = (tail ** (unique, Refl, \item => (There, keep item)))
  where
    0 keep : (item : a) -> (Not (item = x), Elem item (x :: tail)) -> Elem item tail
    keep _ (diff, Here) = void (diff Refl)
    keep item (_, There next) = next
removePosition x (head :: tail) (There later) (UniqueCons fresh unique) = case removePosition x tail later unique of
  (rest ** (uniqueRest, count, tracks)) => (head :: rest ** (UniqueCons (\next => fresh (fst (tracks head) next)) uniqueRest,
    cong S count, \item => (back item (fst (tracks item)), forward item (snd (tracks item)))))
  where
    0 back : {rest : List a} -> (item : a) -> (Elem item rest -> Elem item tail) -> Elem item (head :: rest) -> Elem item (head :: tail)
    back _ go Here = Here
    back item go (There later) = There (go later)

    0 forward : {rest : List a} -> (item : a) -> ((Not (item = x), Elem item tail) -> Elem item rest) ->
      (Not (item = x), Elem item (head :: tail)) -> Elem item (head :: rest)
    forward _ go (diff, Here) = Here
    forward item go (diff, There later) = There (go (diff, later))

||| Cardinality is monotone under a finite injection on actual membership
||| witnesses. No ordering of the source and destination is necessary.
export
0 finiteInjectionCount : {a, b : Type} -> (xs : List a) -> (ys : List b) ->
  UniqueKeys xs -> UniqueKeys ys -> (move : (x : a) -> Elem x xs -> b) ->
  ((x : a) -> (px : Elem x xs) -> Elem (move x px) ys) ->
  ((x, y : a) -> (px : Elem x xs) -> (py : Elem y xs) -> move x px = move y py -> x = y) -> LTE (length xs) (length ys)
finiteInjectionCount [] ys us vs move covers injective = LTEZero
finiteInjectionCount (head :: tail) ys (UniqueCons headAbsent unique) dest move covers injective =
  case removePosition (move head Here) ys (covers head Here) dest of
    (rest ** (remaining, size, tracks)) => replace {p = LTE (S (length tail))} (sym size)
      (LTESucc (finiteInjectionCount tail rest unique remaining (\x, at => move x (There at))
        (\x, at => snd (tracks (move x (There at)))
          ((\equal => headAbsent (replace {p = \item => Elem item tail} (injective x head (There at) Here equal) at)), covers x (There at)))
        (\x, y, px, py => injective x y (There px) (There py))))
