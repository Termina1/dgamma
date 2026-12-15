module DGamma.R274AdjacentTally

import Data.Nat
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R274IncAt
import DGamma.R274IncAtFacts

%default total
%unbound_implicits off

||| Add one actual transposition to a tail's displacement balance.
||| A left-source hit moves right by one; a right-source hit moves left.
public export
0 r274AdjacentTally : {point, post, pre : Nat} ->
  (final, leftTail, rightTail, origin, leftOrigin, rightOrigin : Nat) ->
  AdjacentSwapOrdinalRelation point post pre ->
  (origin = leftOrigin -> pre = point) -> (pre = point -> origin = leftOrigin) ->
  (origin = rightOrigin -> pre = S point) -> (pre = S point -> origin = rightOrigin) ->
  final + rightTail = post + leftTail ->
  final + r274IncAt origin rightOrigin rightTail = pre + r274IncAt origin leftOrigin leftTail
r274AdjacentTally {point} final l r origin left right (AdjacentPrefixOrdinal before) leftAt _ rightAt _ tail =
  rewrite snd (r274IncAtFacts origin left l) (\same => succNotLTEpred (replace {p = \at => LT at point} (leftAt same) before)) in
  rewrite snd (r274IncAtFacts origin right r) (\same => succNotLTEpred (replace {p = \at => LT at (S point)} (rightAt same) (lteSuccRight before))) in tail
r274AdjacentTally {point} final l r origin left right AdjacentMovedRightOrdinal leftAt _ _ isRight tail =
  rewrite snd (r274IncAtFacts origin left l) (\same => succNotLTEpred (replace {p = LTE (S point)} (leftAt same) reflexive)) in
  rewrite fst (r274IncAtFacts origin right r) (isRight Refl) in
  trans (sym (plusSuccRightSucc final r)) (cong S tail)
r274AdjacentTally {point} final l r origin left right AdjacentMovedLeftOrdinal _ isLeft rightAt _ tail =
  rewrite fst (r274IncAtFacts origin left l) (isLeft Refl) in
  rewrite snd (r274IncAtFacts origin right r) (\same => succNotLTEpred (replace {p = \at => LTE at point} (rightAt same) reflexive)) in
  trans tail (plusSuccRightSucc point l)
r274AdjacentTally {point} final l r origin left right (AdjacentSuffixOrdinal after) leftAt _ rightAt _ tail =
  rewrite snd (r274IncAtFacts origin left l) (\same => succNotLTEpred (lteSuccLeft (replace {p = LTE (S (S point))} (leftAt same) after))) in
  rewrite snd (r274IncAtFacts origin right r) (\same => succNotLTEpred (replace {p = LTE (S (S point))} (rightAt same) after)) in tail
