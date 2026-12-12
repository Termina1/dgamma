module DGamma.L2R51ActualPreparedStructure

import Builtin
import Prelude.Basics
import Prelude.Types
import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R34Native
import DGamma.L2R50SiblingContinuation
import DGamma.L2R50SiblingSchedule
import DGamma.L2R51PreparedStructure
import DGamma.L2R51PreparedOrdering

%default total
%unbound_implicits off

||| Read the structural capital at the exact two R50 prepared splices.
||| The order object is at the same original state used by its schedule.
export
0 r44PreparedStructureAndOrder :
  (the ((base : SiblingRouteBasis) -> SiblingLives (originalBoundary base) -> SiblingLives (returnedBoundary base) -> Type)
    (\base, left, right =>
      (PreparedReplayStructure (extendSiblingBase (appendTransitions siblingPrefix (releaseRouteTrace (originalRelease base))) left),
       PreparedReplayStructure (extendSiblingBase (appendTransitions siblingPrefix (releaseRouteTrace (returnedRelease base))) right),
       SupportOrderingCapital Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) (afterFive left))))
    r44SiblingBasis r44ActualOriginalLives r44ActualReturnedLives
r44PreparedStructureAndOrder = siblingPreparedStructureAndOrder r44SiblingBasis r44ActualOriginalLives r44ActualReturnedLives
