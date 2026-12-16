module DGamma.L2R65ProveRootEightCapital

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

%default total
%unbound_implicits off

||| Co-index ATTACH membership and earliest compatibility on the same
||| local tape. The sole transport erases an appended empty suffix;
||| neither execution nor any intermediate state is replaced.
export
0 proveRootEightCapital : {start : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {provider : Fiber Nat Bool (\_ => Unit) Unit String} -> (episode : ReleasedEpisode start provider) ->
  (born : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (MkSystemState (releaseWorld (released episode)) (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells (released episode))))
    (OInsert 8 Root (publishingRoot True)) OInsertTag) -> RootEightCapital episode born
proveRootEightCapital episode born = MkRootEightCapital
  (rootEightEarliest (released episode) (MoreTransitions beginEdge (childReleaseLead episode)) born)
  (replace {p = \tape => AttachedBundleOccurrence Nat Bool Unit String (\_ => Unit)
    (fst fixtureDictionaries) (snd fixtureDictionaries) tape (OInsert 8 Root (publishingRoot True))
      (transitionCount (freshRootHistory episode))}
    (cong (MoreTransitions beginEdge) (dropEnd (attachedBodyTape episode born)))
    (rootEightPlaced episode NoTransitions NoLifecycleByEnd born))
  where
    beginEdge : Transition (ownerBorn (arrival episode)) (earlyApplicationFinal (opening episode))
    beginEdge = Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
      (LBegin 6) LBeginTag (earlyApplicationChecked (opening episode))

    0 dropEnd : {first, last : SystemState Nat Bool (\_ => Unit) Unit String} -> (tape : Transitions first last) ->
      appendTransitions tape NoTransitions = tape
    dropEnd NoTransitions = Refl
    dropEnd (MoreTransitions edge rest) = cong (MoreTransitions edge) (dropEnd rest)
