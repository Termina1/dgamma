module DGamma.L2R65FreshRootHistory

import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R10OrdinalData
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R41ReleasePhase
import DGamma.L2R60NativeRemovalPrefix
import DGamma.L2R65OwnerArrival
import DGamma.L2R65ChildBirth
import DGamma.L2R65OwnerFinished
import DGamma.L2R65ChildRelease
import DGamma.L2R65ReleasedEpisode
import DGamma.L2R65ChildReleaseLead

%default total
%unbound_implicits off

||| Owner6's actual Begin followed by the whole release core, ending
||| immediately before the attempted attached root.
public export
0 freshRootHistory : {start : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {provider : Fiber Nat Bool (\_ => Unit) Unit String} -> (episode : ReleasedEpisode start provider) ->
  Transitions (ownerBorn (arrival episode))
    (MkSystemState (releaseWorld (released episode)) (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells (released episode))))
freshRootHistory episode = MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
  (LBegin 6) LBeginTag (earlyApplicationChecked (opening episode)))
  (appendTransitions (childReleaseLead episode) (nativeRemovalPrefix (childRoute (released episode))))
