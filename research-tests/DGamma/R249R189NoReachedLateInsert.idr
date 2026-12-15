module DGamma.R249R189NoReachedLateInsert

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5RawClosingRankSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R228R182State
import DGamma.R228R182Capital
import DGamma.R228R182Blocks
import DGamma.R249AbsentFromReplayOrigin
import DGamma.R249LocatePhysicalRead
import DGamma.R249OrdinalAcrossCrossings
import DGamma.R249R189BlocksNoRoot
import DGamma.R249R189NoSourceInsert

%default total
%unbound_implicits off

||| Registration scan boundary, not a full reached syntax classifier.
||| A late root would have a late original root; a child would have an
||| original child. Both are excluded by original physical reads.
public export
0 r249R189NoReachedLateInsert :
  {swap : AdjacentActorOrderSwap Nat [0,1] [1,0]} ->
  {safety : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle} ->
  (step : OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle safety) ->
  (offset, actor : Nat) -> (parent : Parent Nat) -> (component : Component R45Key R45Value Unit String) ->
  rawClosingActionAt Nat R45Key Unit String R45Value (S (S offset)) (blockSwapTrace step) = Just (OInsert actor parent component) -> Void
r249R189NoReachedLateInsert {swap} {safety} step offset actor Root component read =
  case r249LocatePhysicalRead (blockSwapTrace step) (S (S offset)) (OInsert actor Root component) read of
    (hit ** at) => fst r249R189NoSourceInsert offset actor Root component
      (trans (sym (cong (\ordinal => rawClosingActionAt Nat R45Key Unit String R45Value ordinal (restoredIndependentTrace False))
        (trans (r249OrdinalAcrossCrossings (blockCrossingLabels (blockSwapWholeDerivation step)) (OInsert actor Root component)
          (r249R189BlocksNoRoot (actorLeft swap) (safetyLeftInOrder safety) actor component)
          (r249R189BlocksNoRoot (actorRight swap) (safetyRightInOrder safety) actor component) hit) at)))
        (rawClosingActionAtLocated Nat R45Key Unit String R45Value (restoredIndependentTrace False) (OInsert actor Root component)
          (replayActionOrigin (blockSwapOccurrenceCorrespondence step) hit)))
r249R189NoReachedLateInsert step offset actor (ChildOf parent) component read =
  case r249LocatePhysicalRead (blockSwapTrace step) (S (S offset)) (OInsert actor (ChildOf parent) component) read of
    (hit ** _) => r249AbsentFromReplayOrigin (restoredIndependentTrace False) (blockSwapOccurrenceCorrespondence step)
      (OInsert actor (ChildOf parent) component) (\ordinal => snd r249R189NoSourceInsert ordinal actor parent component) hit
