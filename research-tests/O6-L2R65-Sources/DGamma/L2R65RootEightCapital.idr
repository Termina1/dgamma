module DGamma.L2R65RootEightCapital

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R10OrdinalData
import DGamma.L2R53Publisher
import DGamma.L2R65OwnerArrival
import DGamma.L2R65ChildBirth
import DGamma.L2R65OwnerFinished
import DGamma.L2R65ChildRelease
import DGamma.L2R65ReleasedEpisode
import DGamma.L2R65RootEightTape
import DGamma.L2R65RootEightOccurrence
import DGamma.L2R65FreshRootHistory

%default total
%unbound_implicits off

||| Both production certificates on one local execution from owner6 birth
||| to the reached Root8 birth. This is not an all-root canonical schedule.
public export
record RootEightCapital {start : SystemState Nat Bool (\_ => Unit) Unit String}
  {provider : Fiber Nat Bool (\_ => Unit) Unit String} (episode : ReleasedEpisode start provider)
  (born : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (MkSystemState (releaseWorld (released episode)) (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells (released episode))))
    (OInsert 8 Root (publishingRoot True)) OInsertTag) where
  constructor MkRootEightCapital
  0 rootEightEarliestAt : EarliestAvailableRootBirth Nat Bool Unit String (\_ => Unit)
    (fst fixtureDictionaries) (snd fixtureDictionaries) (appendTransitions (freshRootHistory episode) (rootEightTape born))
    8 (publishingRoot True) (rootEightOccurrence (freshRootHistory episode) born)
  0 rootEightMemberAt : AttachedBundleOccurrence Nat Bool Unit String (\_ => Unit)
    (fst fixtureDictionaries) (snd fixtureDictionaries) (appendTransitions (freshRootHistory episode) (rootEightTape born))
    (OInsert 8 Root (publishingRoot True)) (transitionCount (freshRootHistory episode))
