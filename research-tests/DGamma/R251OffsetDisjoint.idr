module DGamma.R251OffsetDisjoint

import Data.Nat

%default total
%unbound_implicits off

||| A position inside the first half-open range precedes every position
||| at or beyond the second opening. The second width is not needed.
public export
0 r251OffsetDisjoint : (earlyBase, earlyBody, lateBase : Nat) ->
  LTE (earlyBase + S earlyBody) lateBase ->
  (earlyPos, latePos : Nat) -> LTE (S earlyPos) (S earlyBody) ->
  Not (earlyBase + earlyPos = lateBase + latePos)
r251OffsetDisjoint earlyBase earlyBody lateBase boundary earlyPos latePos inside same =
  succNotLTEpred (replace {p = LTE (S (earlyBase + earlyPos))} (sym same)
    (transitive (replace {p = \edge => LTE edge (earlyBase + S earlyBody)}
      (sym (plusSuccRightSucc earlyBase earlyPos))
      (plusLteMonotoneLeft earlyBase (S earlyPos) (S earlyBody) inside))
      (transitive boundary (lteAddRight lateBase))))
