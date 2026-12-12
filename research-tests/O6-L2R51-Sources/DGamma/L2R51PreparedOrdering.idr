module DGamma.L2R51PreparedOrdering

import Builtin
import Prelude.Basics
import Prelude.Types
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R34Native
import DGamma.L2R38SupportRoster
import DGamma.L2R50SiblingContinuation
import DGamma.L2R51PreparedStructure

%default total
%unbound_implicits off

||| Produce structural capital on both prepared branches. Order is
||| chosen and proved on the ORIGINAL final state, not the reached one.
export
0 siblingPreparedStructureAndOrder : (base : SiblingRouteBasis) ->
  (left : SiblingLives (originalBoundary base)) -> (right : SiblingLives (returnedBoundary base)) ->
  (PreparedReplayStructure (extendSiblingBase (appendTransitions siblingPrefix (releaseRouteTrace (originalRelease base))) left),
   PreparedReplayStructure (extendSiblingBase (appendTransitions siblingPrefix (releaseRouteTrace (returnedRelease base))) right),
   SupportOrderingCapital Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) (afterFive left))
siblingPreparedStructureAndOrder base left right = case observeSiblingLives left (originalBoundaryCells base) of
  (_, _, finalCells) =>
    (siblingBranchStructure (originalRelease base) left (originalBoundaryCells base),
     siblingBranchStructure (returnedRelease base) right (returnedBoundaryCells base),
     MkSupportOrderingCapital [0,3,4,5] (root45Linearizes (afterFive left) finalCells))
