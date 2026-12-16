module DGamma.L2R100AppendAfterOccurrence

import Data.DPair
import DGamma.Calculus
import DGamma.CP3

%default total
%unbound_implicits off

||| Extend an actual occurrence with the reached suffix, retaining the
||| exact original local ordinal and the same checked transition.
export
0 appendAfterOccurrence : {0 a, b, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 action : Action Nat Bool (\_ => Unit) Unit String} -> {0 segment : Transitions a b} ->
  (site : LocatedActionOccurrence action segment) -> (tail : Transitions b z) ->
  (later : LocatedActionOccurrence action (appendTransitions segment tail) **
    locatedActionOrdinal later = locatedActionOrdinal site)
appendAfterOccurrence (MkLocatedActionOccurrence start after prior edge rest label split) tail =
  (MkLocatedActionOccurrence start after prior edge (appendTransitions rest tail) label
    (trans (sym (appendTransitionsAssociative prior (MoreTransitions edge rest) tail))
      (cong (\segment => appendTransitions segment tail) split)) ** Refl)
