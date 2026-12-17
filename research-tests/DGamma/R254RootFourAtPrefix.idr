module DGamma.R254RootFourAtPrefix

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Core
import DGamma.CP3
import DGamma.CP5ConfluenceRankObservationSpike
import DGamma.CP5O19CartesianColumnsSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R254FirstReturnLabelWord
import Data.List

%default total
%unbound_implicits off

||| Cut the genuine early trace at its Root4 birth, retaining its exact
||| physical index and the two authentic transitions from birth to the cut.
public export
0 r254RootFourAtPrefix :
  {first, early : SystemState Nat R45Key R45Value Unit String} -> (trace : Transitions first early) ->
  o19ActionWord trace = take 8 r254FirstReturnLabelWord ++ [OInsert 4 Root r45Child, LBegin 2, LAdvance 2] ->
  (birth : LocatedActionOccurrence (OInsert 4 Root r45Child) trace **
    (locatedActionOrdinal birth = 8, o19ActionWord (afterActionOccurrence birth) = [LBegin 2, LAdvance 2]))
r254RootFourAtPrefix {first} {early} trace word =
  consume (o19CutByWord (take 8 r254FirstReturnLabelWord) [OInsert 4 Root r45Child, LBegin 2, LAdvance 2] trace word)
  where
    0 reify : {middle : SystemState Nat R45Key R45Value Unit String} ->
      (before : Transitions first middle) -> (suffix : Transitions middle early) ->
      appendTransitions before suffix = trace ->
      o19ActionWord suffix = [OInsert 4 Root r45Child, LBegin 2, LAdvance 2] -> transitionCount before = 8 ->
      (birth : LocatedActionOccurrence (OInsert 4 Root r45Child) trace **
        (locatedActionOrdinal birth = 8, o19ActionWord (afterActionOccurrence birth) = [LBegin 2, LAdvance 2]))
    reify before NoTransitions split labels count = case labels of Refl impossible
    reify before (MoreTransitions step rest) split labels count =
      (MkLocatedActionOccurrence _ _ before step rest (fst (consInjective labels)) split ** (count, snd (consInjective labels)))

    0 consume : O19WordCut Nat R45Key Unit String R45Value (take 8 r254FirstReturnLabelWord)
      [OInsert 4 Root r45Child, LBegin 2, LAdvance 2] trace ->
      (birth : LocatedActionOccurrence (OInsert 4 Root r45Child) trace **
        (locatedActionOrdinal birth = 8, o19ActionWord (afterActionOccurrence birth) = [LBegin 2, LAdvance 2]))
    consume (MkO19WordCut middle before afterBirth split preWord suffixWord beforeCount) =
      reify before afterBirth split suffixWord beforeCount
