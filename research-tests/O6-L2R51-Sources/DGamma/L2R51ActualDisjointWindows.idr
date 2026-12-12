module DGamma.L2R51ActualDisjointWindows

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import Data.DPair
import Data.List
import Data.List.Elem
import Data.Nat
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
import DGamma.L2R51ActualScheduleReplay
import DGamma.L2R51PhysicalRanges

%default total
%unbound_implicits off

||| Supply the disjoint-range field for the very block selector on the
||| actual R50 schedule returned by A20, not separate nominal windows.
||| Preserve its correspondence at the same returned trace.
export
0 r44ReplayAndDisjointWindows :
  (the ((base : SiblingRouteBasis) -> SiblingLives (originalBoundary base) -> Type)
    (\base, left =>
      (schedule : CanonicalSchedule Nat Bool Unit String (\key => Unit) (finiteSiblingProtocol [Just True, Just False, Nothing])
        (fst fixtureDictionaries) (snd fixtureDictionaries)
        (extendSiblingBase (appendTransitions siblingPrefix (releaseRouteTrace (originalRelease base))) left) **
        (RelationalReplayCorrespondence Nat Bool Unit String (\key => Unit)
          (extendSiblingBase (appendTransitions siblingPrefix (releaseRouteTrace (originalRelease base))) left) (canonicalTrace schedule),
         (earlier, later : Nat) -> (p : Elem earlier (supportOrder schedule)) -> (q : Elem later (supportOrder schedule)) ->
          BeforeIn earlier later (supportOrder schedule) -> (i, j : Nat) ->
          LTE (S i) (S (transitionCount (blockBody (canonicalBlock schedule earlier p)))) ->
          LTE (S j) (S (transitionCount (blockBody (canonicalBlock schedule later q)))) ->
          Not (transitionCount (traceBeforeBlock (canonicalBlock schedule earlier p)) + i =
            transitionCount (traceBeforeBlock (canonicalBlock schedule later q)) + j)))))
    r44SiblingBasis r44ActualOriginalLives
r44ReplayAndDisjointWindows = exercise r44ClosedPreparedScheduleReplay
  where
    0 exercise : {0 init, fin, replayEnd : SystemState Nat Bool (\key => Unit) Unit String} ->
      {0 original : Transitions init fin} -> {0 reached : Transitions init replayEnd} ->
      (certified : (schedule : CanonicalSchedule Nat Bool Unit String (\key => Unit) (finiteSiblingProtocol [Just True, Just False, Nothing])
        (fst fixtureDictionaries) (snd fixtureDictionaries) original **
          (the (cut : SystemState Nat Bool (\key => Unit) Unit String ** Transitions init cut)
            (canonicalFinal schedule ** canonicalTrace schedule) = (replayEnd ** reached),
           supportOrder schedule = [0,3,4,5],
           endpointWithdrawnNames (canonicalEndpoint schedule) = [],
           endpointWithdrawnGenerations (canonicalEndpoint schedule) = [],
           RelationalReplayCorrespondence Nat Bool Unit String (\key => Unit) original (canonicalTrace schedule)))) ->
      (schedule : CanonicalSchedule Nat Bool Unit String (\key => Unit) (finiteSiblingProtocol [Just True, Just False, Nothing])
        (fst fixtureDictionaries) (snd fixtureDictionaries) original **
        (RelationalReplayCorrespondence Nat Bool Unit String (\key => Unit) original (canonicalTrace schedule),
         (earlier, later : Nat) -> (p : Elem earlier (supportOrder schedule)) -> (q : Elem later (supportOrder schedule)) ->
          BeforeIn earlier later (supportOrder schedule) -> (i, j : Nat) ->
          LTE (S i) (S (transitionCount (blockBody (canonicalBlock schedule earlier p)))) ->
          LTE (S j) (S (transitionCount (blockBody (canonicalBlock schedule later q)))) ->
          Not (transitionCount (traceBeforeBlock (canonicalBlock schedule earlier p)) + i =
            transitionCount (traceBeforeBlock (canonicalBlock schedule later q)) + j)))
    exercise (schedule ** (_, _, _, _, replay)) = (schedule ** (replay, \early, late, p, q, before =>
      disjointByPhysicalGap (canonicalBlock schedule early p) (canonicalBlock schedule late q)
        (blocksFollowOrder schedule early late p q before)))
