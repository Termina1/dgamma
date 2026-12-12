module DGamma.L2R50SiblingSchedule

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import Data.Bool
import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.CP3
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R34Release
import DGamma.L2R35LeafSuffix
import DGamma.L2R35OriginalNeutralPair
import DGamma.L2R35ObservedOpening
import DGamma.L2R38SupportRoster
import DGamma.L2R38Root45Cells
import DGamma.L2R39ParentStem
import DGamma.L2R44CanonicalRun
import DGamma.L2R45Source
import DGamma.L2R45Call
import DGamma.L2R45CallFacts
import DGamma.L2R45Survivor
import DGamma.L2R45Roots
import DGamma.L2R47Route
import DGamma.L2R47Original
import DGamma.L2R48ActualEndpoint
import DGamma.L2R50SiblingContinuation
import DGamma.L2R50OrderedSelection
import DGamma.L2R50SiblingWindows

%default total
%unbound_implicits off

||| Build a production schedule indexed by the original splice; return
||| its reached state and tape equality alongside it at the same indices.
||| Neither chosen blocks nor production placement/history are inputs.
export
0 scheduleOnSiblingContinuation : (base : SiblingRouteBasis) ->
  (left : SiblingLives (originalBoundary base)) -> (right : SiblingLives (returnedBoundary base)) ->
  (schedule : CanonicalSchedule Nat Bool Unit String (\key => Unit) (finiteSiblingProtocol [Just True, Just False, Nothing])
    (fst fixtureDictionaries) (snd fixtureDictionaries)
    (extendSiblingBase (appendTransitions siblingPrefix (releaseRouteTrace (originalRelease base))) left) **
   (the (cut : SystemState Nat Bool (\key => Unit) Unit String ** Transitions (siblingState 0) cut)
      (canonicalFinal schedule ** canonicalTrace schedule) =
     (afterFive right ** extendSiblingBase (appendTransitions siblingPrefix (releaseRouteTrace (returnedRelease base))) right),
    supportOrder schedule = [0,3,4,5],
    endpointWithdrawnNames (canonicalEndpoint schedule) = [],
    endpointWithdrawnGenerations (canonicalEndpoint schedule) = []))
scheduleOnSiblingContinuation base left right = case observeSiblingLives left (originalBoundaryCells base) of
  (_, _, originalCells) => case siblingExtensionEndpoint base left right of
    (relation ** (namesEmpty, generationsEmpty, history)) => case returnedOrderOnContinuation base right of
      MkOrderedFour choose ordered =>
        (MkCanonicalSchedule (afterFive right) (extendSiblingBase (appendTransitions siblingPrefix (releaseRouteTrace (returnedRelease base))) right)
          (literalOnSiblingExtension base left right)
          (siblingExtensionLicensed (originalRelease base) left) (siblingExtensionLicensed (returnedRelease base) right)
          [0,3,4,5] (root45Linearizes (afterFive left) originalCells)
          choose ordered
          (coverWithThreeLives (fst fixtureDictionaries) (snd fixtureDictionaries)
            (coverRoutedPrefix Here (returnedRelease base)) (childLife right) (fourLife right) (fiveLife right)
            (There Here) (There (There Here)) (There (There (There Here))))
          (placementOnSiblingExtension base left right) relation history ** (Refl, Refl, namesEmpty, generationsEmpty))


||| A production CanonicalSchedule family on the actual R44 call's
||| original and normalized release tapes. Six checked lives can vary.
||| Its returned trace is specified, not just existentially hidden.
export
0 scheduleOnR44Return :
  (the (SiblingRouteBasis -> Type)
    (\base => (left : SiblingLives (originalBoundary base)) -> (right : SiblingLives (returnedBoundary base)) ->
      (schedule : CanonicalSchedule Nat Bool Unit String (\key => Unit) (finiteSiblingProtocol [Just True, Just False, Nothing])
        (fst fixtureDictionaries) (snd fixtureDictionaries)
        (extendSiblingBase (appendTransitions siblingPrefix (releaseRouteTrace (originalRelease base))) left) **
        (the (cut : SystemState Nat Bool (\key => Unit) Unit String ** Transitions (siblingState 0) cut)
           (canonicalFinal schedule ** canonicalTrace schedule) =
         (afterFive right ** extendSiblingBase (appendTransitions siblingPrefix (releaseRouteTrace (returnedRelease base))) right),
         supportOrder schedule = [0,3,4,5],
         endpointWithdrawnNames (canonicalEndpoint schedule) = [],
         endpointWithdrawnGenerations (canonicalEndpoint schedule) = [])))) r44SiblingBasis
scheduleOnR44Return = scheduleOnSiblingContinuation r44SiblingBasis


||| Exercise a genuine returned branch including its actual Child3
||| check. The two later checked root lives are still parameterized.
export
0 scheduleAfterR44Child :
  (the ((base : SiblingRouteBasis) -> (childEnd : SystemState Nat Bool (\key => Unit) Unit String) ->
       ({0 end4, end5 : SystemState Nat Bool (\key => Unit) Unit String} ->
        EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [4] childEnd end4 ->
        EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [5] end4 end5 ->
        SiblingLives (returnedBoundary base)) -> Type)
    (\base, childEnd, continueAt => (left : SiblingLives (originalBoundary base)) ->
      {0 end4, end5 : SystemState Nat Bool (\key => Unit) Unit String} ->
      (four : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [4] childEnd end4) ->
      (five : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [5] end4 end5) ->
      (schedule : CanonicalSchedule Nat Bool Unit String (\key => Unit) (finiteSiblingProtocol [Just True, Just False, Nothing])
        (fst fixtureDictionaries) (snd fixtureDictionaries)
        (extendSiblingBase (appendTransitions siblingPrefix (releaseRouteTrace (originalRelease base))) left) **
        (the (cut : SystemState Nat Bool (\key => Unit) Unit String ** Transitions (siblingState 0) cut)
           (canonicalFinal schedule ** canonicalTrace schedule) =
         (afterFive (continueAt four five) ** extendSiblingBase
           (appendTransitions siblingPrefix (releaseRouteTrace (returnedRelease base))) (continueAt four five)),
         supportOrder schedule = [0,3,4,5],
         endpointWithdrawnNames (canonicalEndpoint schedule) = [],
         endpointWithdrawnGenerations (canonicalEndpoint schedule) = []))))
    r44SiblingBasis (earlyApplicationFinal canonicalNeutralFinish) r44AfterActualChild
scheduleAfterR44Child left four five = scheduleOnR44Return left (r44AfterActualChild four five)
