module DGamma.L2R66PositiveAttachment

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R10OrdinalData
import DGamma.L2R53Publisher
import DGamma.L2R65OwnerArrival
import DGamma.L2R65ChildBirth
import DGamma.L2R65OwnerFinished
import DGamma.L2R65ChildRelease
import DGamma.L2R65ReleasedEpisode
import DGamma.L2R65RootEightCapital

%default total
%unbound_implicits off

||| Native positive capital, indexed by the genuine published state and
||| its provider. No equality to the old opaque Maybe is built into it.
public export
record PositiveAttachment (start : SystemState Nat Bool (\_ => Unit) Unit String)
  (provider : Fiber Nat Bool (\_ => Unit) Unit String) where
  constructor MkPositiveAttachment
  releasedEpisode : ReleasedEpisode start provider
  rootEight : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (MkSystemState (releaseWorld (released releasedEpisode)) (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells (released releasedEpisode))))
    (OInsert 8 Root (publishingRoot True)) OInsertTag
  0 rootEightRow : lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    @{fst fixtureDictionaries} 8 (registry (earlyApplicationFinal rootEight)) = Just (freshFiber (publishingRoot True) Root)
  0 localCapital : RootEightCapital releasedEpisode rootEight
