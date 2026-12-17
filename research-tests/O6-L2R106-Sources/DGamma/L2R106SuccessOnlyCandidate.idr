module DGamma.L2R106SuccessOnlyCandidate

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5UniqueRawNameInsertions
import DGamma.L2R103RootBirthAt
import DGamma.L2R103FiveBeforeBirth
import DGamma.L2R105TrialSuccess
import DGamma.L2R106FoundFive
import DGamma.L2R106SuccessFiveSite

%default total
%unbound_implicits off

||| Supplied raw-name uniqueness identifies the discovered birth with the
||| success certificate's original cut edge, regardless of parent/payload.
export
0 successOnlyCandidate : {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 tape : Transitions a z} -> {0 j, other : Nat} ->
  {0 ne, initialName : DecEq Nat} -> {0 ke, initialKey : DecEq Bool} ->
  (0 unique : UniqueRawNameInsertions Nat Bool Unit String (\_ => Unit) initialName initialKey tape) ->
  (0 anchor : FoundFive tape j) -> TrialSuccess ne ke tape other -> other = j + 5
successOnlyCandidate {tape} {j} unique anchor success = fromCut (successFiveSite success)
  where
    0 fromCut : FoundFive tape (predecessorOrdinal (successfulCut success)) -> other = j + 5
    fromCut actual =
      trans (sym (trans (ordinalDistance (successfulCut success)) (rootAtSlot (successfulBirth success))))
        (cong (+ 5) (trans (sym (fiveAtSlot actual))
          (trans (uniqueInsertionPosition unique 5 (fiveParent actual) (fiveParent anchor)
            (fivePayload actual) (fivePayload anchor) (fiveSite actual) (fiveSite anchor)) (fiveAtSlot anchor))))
