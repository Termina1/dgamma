module DGamma.L2R51ActualScheduleReplay

import Builtin
import Prelude.Basics
import Prelude.Types
import Data.DPair
import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R50SiblingContinuation
import DGamma.L2R50SiblingSchedule
import DGamma.L2R51ActualBase
import DGamma.L2R51ContinuedReplay
import DGamma.L2R51ScheduleReplay

%default total
%unbound_implicits off

||| The R50 closed production certificate supplies its own reached field;
||| the relational proof follows the R44 base and both genuine sets of
||| checked lives, then transports only by that certificate's readback.
export
0 r44ClosedPreparedScheduleReplay :
  (the ((base : SiblingRouteBasis) -> SiblingLives (originalBoundary base) -> SiblingLives (returnedBoundary base) -> Type)
    (\base, left, right =>
      (schedule : CanonicalSchedule Nat Bool Unit String (\key => Unit) (finiteSiblingProtocol [Just True, Just False, Nothing])
        (fst fixtureDictionaries) (snd fixtureDictionaries)
        (extendSiblingBase (appendTransitions siblingPrefix (releaseRouteTrace (originalRelease base))) left) **
        (the (cut : SystemState Nat Bool (\key => Unit) Unit String ** Transitions (siblingState 0) cut)
           (canonicalFinal schedule ** canonicalTrace schedule) =
         (afterFive right ** extendSiblingBase (appendTransitions siblingPrefix (releaseRouteTrace (returnedRelease base))) right),
         supportOrder schedule = [0,3,4,5],
         endpointWithdrawnNames (canonicalEndpoint schedule) = [],
         endpointWithdrawnGenerations (canonicalEndpoint schedule) = [],
         RelationalReplayCorrespondence Nat Bool Unit String (\key => Unit)
           (extendSiblingBase (appendTransitions siblingPrefix (releaseRouteTrace (originalRelease base))) left) (canonicalTrace schedule)))))
    r44SiblingBasis r44ActualOriginalLives r44ActualReturnedLives
r44ClosedPreparedScheduleReplay = attachPreparedReplay r44ClosedPreparedSchedule
  (siblingLivesOccurrenceReplay r44SiblingBasis r44ActualOriginalLives r44ActualReturnedLives r44BaseOccurrenceReplay)
