module DGamma.R249R189SelectedRootRead

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5RawClosingRankSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R228R182State
import DGamma.R228R182Capital
import DGamma.R228R182Blocks
import DGamma.R249LocateMatchedRoot
import DGamma.R249LocatePhysicalRead
import DGamma.R249R189ReachedRootOrdinal

%default total
%unbound_implicits off

||| A positive root read witnessed by the actual source is present at the
||| correct reached coordinate. The right occurrence comes from the step's
||| external-input match; its ordinal comes separately from the crossings.
public export
0 r249R189SelectedRootRead :
  {swap : AdjacentActorOrderSwap Nat [0,1] [1,0]} ->
  {safety : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle} ->
  (step : OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle safety) ->
  (root : Nat) -> (component : Component R45Key R45Value Unit String) ->
  rawClosingActionAt Nat R45Key Unit String R45Value root (restoredIndependentTrace False) = Just (OInsert root Root component) ->
  rawClosingActionAt Nat R45Key Unit String R45Value root (blockSwapTrace step) = Just (OInsert root Root component)
r249R189SelectedRootRead step root component originalRead =
  case r249LocatePhysicalRead (restoredIndependentTrace False) root (OInsert root Root component) originalRead of
    (sourceHit ** _) => report (r249LocateMatchedRoot (blockSwapSameExternalInputs step) sourceHit (RootInsertStep (locatedAction sourceHit)))
  where
    0 report : (hit : LocatedActionOccurrence (OInsert root Root component) (blockSwapTrace step)) ->
      rawClosingActionAt Nat R45Key Unit String R45Value root (blockSwapTrace step) = Just (OInsert root Root component)
    report hit = trans
      (sym (cong (\ordinal => rawClosingActionAt Nat R45Key Unit String R45Value ordinal (blockSwapTrace step))
        (r249R189ReachedRootOrdinal step root component hit)))
      (rawClosingActionAtLocated Nat R45Key Unit String R45Value (blockSwapTrace step) (OInsert root Root component) hit)
