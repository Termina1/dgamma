module DGamma.R249R189ReachedRootOrdinal

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R228R182State
import DGamma.R228R182Capital
import DGamma.R228R182Blocks
import DGamma.R228R189LegacyTwin
import DGamma.R249OrdinalAcrossCrossings
import DGamma.R249R189BlocksNoRoot

%default total
%unbound_implicits off

||| Derive (do not posit) the reached root's literal ordinal from the actual
||| crossing proof, its native original action occurrence, and physical read.
public export
0 r249R189ReachedRootOrdinal :
  {swap : AdjacentActorOrderSwap Nat [0,1] [1,0]} ->
  {safety : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle} ->
  (step : OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle safety) ->
  (root : Nat) -> (component : Component R45Key R45Value Unit String) ->
  (hit : LocatedActionOccurrence (OInsert root Root component) (blockSwapTrace step)) ->
  locatedActionOrdinal hit = root
r249R189ReachedRootOrdinal {swap} {safety} step root component hit =
  trans (sym (r249OrdinalAcrossCrossings (blockCrossingLabels (blockSwapWholeDerivation step)) (OInsert root Root component)
    (r249R189BlocksNoRoot (actorLeft swap) (safetyLeftInOrder safety) root component)
    (r249R189BlocksNoRoot (actorRight swap) (safetyRightInOrder safety) root component) hit))
    (restoredBirthPosition root (locatedActionOrdinal (replayActionOrigin (blockSwapOccurrenceCorrespondence step) hit))
      (rawInsertionNameAtLocated Nat R45Key Unit String R45Value (restoredIndependentTrace False)
        root Root component (replayActionOrigin (blockSwapOccurrenceCorrespondence step) hit)))
