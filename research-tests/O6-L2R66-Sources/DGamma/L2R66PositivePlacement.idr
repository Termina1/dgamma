module DGamma.L2R66PositivePlacement

import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Decidable
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R41ReleasePhase
import DGamma.L2R53Publisher
import DGamma.L2R60NativeRemovalPrefix
import DGamma.L2R64FalseObserver
import DGamma.L2R65YieldingOwner
import DGamma.L2R65OwnerArrival
import DGamma.L2R65ChildBirth
import DGamma.L2R65OwnerFinished
import DGamma.L2R65ChildRelease
import DGamma.L2R65ReleasedEpisode
import DGamma.L2R65ChildReleaseLead
import DGamma.L2R65RootEightTape
import DGamma.L2R65RootEightOccurrence
import DGamma.L2R65RootEightBundle
import DGamma.L2R65FreshActorCore
import DGamma.L2R65AttachedBodyTape
import DGamma.L2R65LocatedAttached

import DGamma.L2R65RootEightPlaced
import DGamma.L2R65RootEightEarliest
import DGamma.L2R65FreshRootHistory
import DGamma.L2R65RootEightCapital

import DGamma.L2R65ArrivalTape
import DGamma.L2R65AfterPublicationPlacement
import DGamma.L2R66PositiveAttachment

%default total
%unbound_implicits off

||| Root8's two placement certificates on the same nine-edge tape after
||| publication, with the three real arrival edges included.
export
0 positivePlacement : {start : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {provider : Fiber Nat Bool (\_ => Unit) Unit String} -> (positive : PositiveAttachment start provider) ->
  (EarliestAvailableRootBirth Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (appendTransitions (arrivalTape (arrival (releasedEpisode positive)))
      (appendTransitions (freshRootHistory (releasedEpisode positive)) (rootEightTape (rootEight positive))))
    8 (publishingRoot True)
    (rootEightOccurrence (appendTransitions (arrivalTape (arrival (releasedEpisode positive)))
      (freshRootHistory (releasedEpisode positive))) (rootEight positive)),
   AttachedBundleOccurrence Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (appendTransitions (arrivalTape (arrival (releasedEpisode positive)))
      (appendTransitions (freshRootHistory (releasedEpisode positive)) (rootEightTape (rootEight positive))))
    (OInsert 8 Root (publishingRoot True))
    (transitionCount (appendTransitions (arrivalTape (arrival (releasedEpisode positive))) (freshRootHistory (releasedEpisode positive)))))
positivePlacement positive = afterPublicationPlacement (releasedEpisode positive) (rootEight positive)
