module DGamma.L2R63ScheduleAccessibility

import Data.Nat
import Control.WellFounded
import DGamma.L2R63ScheduleLexLess

%default total
%unbound_implicits off

||| Every lexicographic score is accessible. This supplies termination
||| capital to any future producer of decreasing moves; it supplies no
||| move and does not characterize an operational normal form.
export
0 scheduleAccessibility : (score : (Nat, Nat)) -> Accessible ScheduleLexLess score
scheduleAccessibility (life, root) = accInd {rel = LT}
  {P = \primary => (secondary : Nat) -> Accessible ScheduleLexLess (primary, secondary)}
  primaryStep life (wellFounded {rel = LT} life) root
  where
    0 primaryStep : (primary : Nat) ->
      (lowerPrimary : (smaller : Nat) -> LT smaller primary -> (secondary : Nat) -> Accessible ScheduleLexLess (smaller, secondary)) ->
      (secondary : Nat) -> Accessible ScheduleLexLess (primary, secondary)
    primaryStep primary lowerPrimary secondary = accInd {rel = LT}
      {P = \rootRank => Accessible ScheduleLexLess (primary, rootRank)}
      secondaryStep secondary (wellFounded {rel = LT} secondary)
      where
        0 secondaryStep : (rootRank : Nat) ->
          (lowerSecondary : (smaller : Nat) -> LT smaller rootRank -> Accessible ScheduleLexLess (primary, smaller)) ->
          Accessible ScheduleLexLess (primary, rootRank)
        secondaryStep rootRank lowerSecondary = Access (smaller lowerSecondary)
          where
            0 smaller : ((later : Nat) -> LT later rootRank -> Accessible ScheduleLexLess (primary, later)) ->
              (next : (Nat, Nat)) -> ScheduleLexLess next (primary, rootRank) -> Accessible ScheduleLexLess next
            smaller lowerLater (nextLife, nextRoot) (LessLifeDebt decrease) = lowerPrimary nextLife decrease nextRoot
            smaller lowerLater (_, nextRoot) (LessRootDebt Refl decrease) = lowerLater nextRoot decrease
