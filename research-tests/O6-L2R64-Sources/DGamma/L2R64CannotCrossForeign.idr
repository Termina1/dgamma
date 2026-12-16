module DGamma.L2R64CannotCrossForeign

import Data.List
import Data.List.Elem
import Data.List.Quantifiers

%default total
%unbound_implicits off

||| If a contiguous prefix may not include a foreign marker, it cannot
||| contain a target that occurs only beyond that marker. No decidable
||| equality is needed; both the actual split and the absence are proved.
export
0 cannotCrossForeign : {a : Type} -> {blocked, wanted : a} ->
  (prior, later, body, rest : List a) ->
  (0 beforeOnly : Not (Elem wanted prior)) ->
  (0 clean : All (\item => Not (item = blocked)) body) ->
  (0 split : body ++ rest = prior ++ blocked :: later) -> Not (Elem wanted body)
cannotCrossForeign _ _ [] _ _ [] _ hit = absurd hit
cannotCrossForeign {a} [] _ (_ :: _) _ _ (head :: _) exact _ = head (sameHead exact)
  where
    0 sameHead : {x, y : a} -> {xs, ys : List a} -> x :: xs = y :: ys -> x = y
    sameHead Refl = Refl
cannotCrossForeign {a} (priorHead :: prior) later (bodyHead :: body) rest absent (_ :: safe) exact Here =
  absent (replace {p = \item => Elem bodyHead (item :: prior)} (sameHead exact) Here)
  where
    0 sameHead : {x, y : a} -> {xs, ys : List a} -> x :: xs = y :: ys -> x = y
    sameHead Refl = Refl
cannotCrossForeign {a} (_ :: prior) later (_ :: body) rest absent (_ :: safe) exact (There hit) =
  cannotCrossForeign prior later body rest (\found => absent (There found)) safe (sameTail exact) hit
  where
    0 sameTail : {x, y : a} -> {xs, ys : List a} -> x :: xs = y :: ys -> xs = ys
    sameTail Refl = Refl
