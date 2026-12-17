module DGamma.L2R68ThroughSegment

import Data.List
import Data.Nat

%default total
%unbound_implicits off

||| Inclusive scan through a position inside a contiguous word segment.
||| Its right suffix cannot contribute to this position.
export
0 throughSegment : {a, b : Type} -> (step : b -> a -> b) -> (start : b) ->
  (prior, segment, after : List a) -> (n : Nat) -> (0 inside : LT n (length segment)) ->
  foldl step start (take (S (length prior + n)) (prior ++ (segment ++ after))) =
  foldl step (foldl step start prior) (take (S n) segment)
throughSegment step start [] segment after n inside = cong (foldl step start) (within segment after n inside)
  where
    0 within : (front, tail : List a) -> (i : Nat) -> (0 bound : LT i (length front)) ->
      take (S i) (front ++ tail) = take (S i) front
    within [] tail i bound = absurd bound
    within (_ :: _) tail Z bound = Refl
    within (x :: xs) tail (S i) (LTESucc bound) = cong (x ::) (within xs tail i bound)
throughSegment step start (x :: xs) segment after n inside =
  throughSegment step (step start x) xs segment after n inside
