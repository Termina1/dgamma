module DGamma.L2R64UniqueWordSplit

import Data.List
import Data.List.Elem

%default total
%unbound_implicits off

||| Equality of tails after a marker known to occur only at the reference
||| split. The candidate prefix need not be supplied with a uniqueness law.
export
0 uniqueWordSplit : {a : Type} -> {mark : a} -> (before, after, refBefore, refAfter : List a) ->
  (0 notBefore : Not (Elem mark refBefore)) -> (0 notAfter : Not (Elem mark refAfter)) ->
  (0 exact : before ++ mark :: after = refBefore ++ mark :: refAfter) -> after = refAfter
uniqueWordSplit {a} [] after [] refAfter _ _ exact = sameTail exact
  where
    0 sameTail : {x, y : a} -> {xs, ys : List a} -> x :: xs = y :: ys -> xs = ys
    sameTail Refl = Refl
uniqueWordSplit {a} {mark} [] after (head :: rest) refAfter notBefore notAfter exact =
  absurd (notBefore (replace {p = \item => Elem mark (item :: rest)} (sameHead exact) Here))
  where
    0 sameHead : {x, y : a} -> {xs, ys : List a} -> x :: xs = y :: ys -> x = y
    sameHead Refl = Refl
uniqueWordSplit {a} {mark} (_ :: tail) after [] refAfter notBefore notAfter exact =
  absurd (notAfter (replace {p = Elem mark} (sameTail exact) (inTail tail after)))
  where
    0 sameTail : {x, y : a} -> {xs, ys : List a} -> x :: xs = y :: ys -> xs = ys
    sameTail Refl = Refl

    0 inTail : (front, remaining : List a) -> Elem mark (front ++ mark :: remaining)
    inTail [] _ = Here
    inTail (_ :: rest) remaining = There (inTail rest remaining)
uniqueWordSplit {a} (_ :: before) after (_ :: refBefore) refAfter notBefore notAfter exact =
  uniqueWordSplit before after refBefore refAfter (\seen => notBefore (There seen)) notAfter (sameTail exact)
  where
    0 sameTail : {x, y : a} -> {xs, ys : List a} -> x :: xs = y :: ys -> xs = ys
    sameTail Refl = Refl
