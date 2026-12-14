module DGamma.R245MeasuredTripletCoverage

import Data.List
import Data.List.Elem
import Data.Nat

%default total
%unbound_implicits off

||| Exhaust the local two-by-two window of original ordinals measured by
||| the first two root swaps and third terminal/Begin swap. The remaining
||| Terminal/Finish pair is genuinely absent from this three-cell list.
||| This arithmetic never extends the result to the complete owner block.
public export
0 r245MeasuredTripletCoverage :
  (base, left, right : Nat) ->
  Either (left = base) (left = S base) ->
  Either (right = S (S base)) (right = S (S (S base))) ->
  Either (Elem (left, right)
    [(S base, S (S base)), (S base, S (S (S base))), (base, S (S base))])
    ((left, right) = (base, S (S (S base))),
      Not (Elem (left, right)
        [(S base, S (S base)), (S base, S (S (S base))), (base, S (S base))]))
r245MeasuredTripletCoverage base left right (Right leftExact) (Left rightExact) =
  Left (replace {p = \pair => Elem pair [(S base, S (S base)), (S base, S (S (S base))), (base, S (S base))]}
    (sym (cong2 MkPair leftExact rightExact)) Here)
r245MeasuredTripletCoverage base left right (Right leftExact) (Right rightExact) =
  Left (replace {p = \pair => Elem pair [(S base, S (S base)), (S base, S (S (S base))), (base, S (S base))]}
    (sym (cong2 MkPair leftExact rightExact)) (There Here))
r245MeasuredTripletCoverage base left right (Left leftExact) (Left rightExact) =
  Left (replace {p = \pair => Elem pair [(S base, S (S base)), (S base, S (S (S base))), (base, S (S base))]}
    (sym (cong2 MkPair leftExact rightExact)) (There (There Here)))
r245MeasuredTripletCoverage base left right (Left leftExact) (Right rightExact) =
  Right (cong2 MkPair leftExact rightExact, \member => missing
    (replace {p = \pair => Elem pair [(S base, S (S base)), (S base, S (S (S base))), (base, S (S base))]}
      (cong2 MkPair leftExact rightExact) member))
  where
    0 missing : Not (Elem (base, S (S (S base)))
      [(S base, S (S base)), (S base, S (S (S base))), (base, S (S base))])
    missing member = case headOrTail member of
      Left same => noNext base (cong fst same)
      Right later => case headOrTail later of
        Left same => noNext base (cong fst same)
        Right last => case headOrTail last of
          Left same => noNext (S (S base)) (sym (cong snd same))
          Right absent => uninhabited absent
      where
        0 headOrTail : {item, head : (Nat, Nat)} -> {tail : List (Nat, Nat)} ->
          Elem item (head :: tail) -> Either (item = head) (Elem item tail)
        headOrTail Here = Left Refl
        headOrTail (There later) = Right later

        0 noNext : (n : Nat) -> n = S n -> Void
        noNext Z same = case same of Refl impossible
        noNext (S prior) same = noNext prior (cong (\value => case value of Z => Z; S smaller => smaller) same)
