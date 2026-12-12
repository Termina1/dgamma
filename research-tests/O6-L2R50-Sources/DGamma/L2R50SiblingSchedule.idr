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

||| Exercise the production order projection at actual roster positions
||| after the R44 Child3 life, including the intervening Root4 window.
export
0 selectedRootFiveAfterR44Child :
  (the (SiblingRouteBasis -> SystemState Nat Bool (\key => Unit) Unit String -> Type)
    (\base, childEnd => (left : SiblingLives (originalBoundary base)) ->
        {0 end4, end5 : SystemState Nat Bool (\key => Unit) Unit String} ->
        (four : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [4] childEnd end4) ->
        (five : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [5] end4 end5) ->
        (schedule : CanonicalSchedule Nat Bool Unit String (\key => Unit) (finiteSiblingProtocol [Just True, Just False, Nothing])
          (fst fixtureDictionaries) (snd fixtureDictionaries)
          (extendSiblingBase (appendTransitions siblingPrefix (releaseRouteTrace (originalRelease base))) left) **
          child : Elem 3 (supportOrder schedule) ** fifth : Elem 5 (supportOrder schedule) **
          BlockBefore Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) (canonicalTrace schedule) 3 5
            (canonicalBlock schedule 3 child) (canonicalBlock schedule 5 fifth))))
    r44SiblingBasis (earlyApplicationFinal canonicalNeutralFinish)
selectedRootFiveAfterR44Child left four five = readCertificate (scheduleAfterR44Child left four five)
  where
    0 readCertificate : {0 init, final, reachedEnd : SystemState Nat Bool (\key => Unit) Unit String} ->
      {0 old : Transitions init final} -> {0 reached : Transitions init reachedEnd} ->
      (source : (schedule : CanonicalSchedule Nat Bool Unit String (\key => Unit) (finiteSiblingProtocol [Just True, Just False, Nothing])
        (fst fixtureDictionaries) (snd fixtureDictionaries) old **
        (the (cut : SystemState Nat Bool (\key => Unit) Unit String ** Transitions init cut)
           (canonicalFinal schedule ** canonicalTrace schedule) = (reachedEnd ** reached),
         supportOrder schedule = [0,3,4,5],
         endpointWithdrawnNames (canonicalEndpoint schedule) = [],
         endpointWithdrawnGenerations (canonicalEndpoint schedule) = []))) ->
      (found : CanonicalSchedule Nat Bool Unit String (\key => Unit) (finiteSiblingProtocol [Just True, Just False, Nothing])
        (fst fixtureDictionaries) (snd fixtureDictionaries) old **
        child : Elem 3 (supportOrder found) ** fifth : Elem 5 (supportOrder found) **
        BlockBefore Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) (canonicalTrace found) 3 5
          (canonicalBlock found 3 child) (canonicalBlock found 5 fifth))
    0 readPositions : {0 init, final : SystemState Nat Bool (\key => Unit) Unit String} -> {0 old : Transitions init final} ->
      (schedule : CanonicalSchedule Nat Bool Unit String (\key => Unit) (finiteSiblingProtocol [Just True, Just False, Nothing])
        (fst fixtureDictionaries) (snd fixtureDictionaries) old) -> (0 rosterRead : supportOrder schedule = [0,3,4,5]) ->
      (found : CanonicalSchedule Nat Bool Unit String (\key => Unit) (finiteSiblingProtocol [Just True, Just False, Nothing])
        (fst fixtureDictionaries) (snd fixtureDictionaries) old **
        child : Elem 3 (supportOrder found) ** fifth : Elem 5 (supportOrder found) **
        BlockBefore Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) (canonicalTrace found) 3 5
          (canonicalBlock found 3 child) (canonicalBlock found 5 fifth))
    readPositions schedule rosterRead = (schedule ** child3 ** root5 ** blocksFollowOrder schedule 3 5 child3 root5 strict)
      where
        0 child3 : Elem 3 (supportOrder schedule)
        child3 = replace {p = Elem 3} (sym rosterRead) (There Here)
        0 root5 : Elem 5 (supportOrder schedule)
        root5 = replace {p = Elem 5} (sym rosterRead) (There (There (There Here)))
        0 strict : BeforeIn 3 5 (supportOrder schedule)
        strict = replace {p = BeforeIn 3 5} (sym rosterRead) (BeforeThere (BeforeHere (There Here)))
    readCertificate (schedule ** (_, rosterRead, _, _)) = readPositions schedule rosterRead

||| The original family argument is the actual separately checked AB
||| Child3 and two-root suffix; no copied returned-side application.
public export
0 r44ActualOriginalLives : SiblingLives (originalBoundary r44SiblingBasis)
r44ActualOriginalLives = MkSiblingLives (earlyApplicationFinal originalNeutralFinish)
  (DPair.fst originalRoot4Life) (DPair.fst originalRoot5Life)
  originalNeutralPair (DPair.snd originalRoot4Life) (DPair.snd originalRoot5Life)

||| The returned family argument uses all three lives on R44's own
||| path. The earlier original argument has a different release route.
public export
0 r44ActualReturnedLives : SiblingLives (returnedBoundary r44SiblingBasis)
r44ActualReturnedLives = r44AfterActualChild (DPair.snd canonicalRoot4Life) (DPair.snd canonicalRoot5Life)

||| Fully instantiate the producer at both actual checked continuations.
||| The indices are the producer's physical splices, without an extra
||| conversion to a separately named historical full tape.
export
0 r44ClosedPreparedSchedule :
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
         endpointWithdrawnGenerations (canonicalEndpoint schedule) = []))))
    r44SiblingBasis r44ActualOriginalLives r44ActualReturnedLives
r44ClosedPreparedSchedule = scheduleOnR44Return r44ActualOriginalLives r44ActualReturnedLives
