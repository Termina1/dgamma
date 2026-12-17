module DGamma.L2R65RootEightBundle

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R10OrdinalData
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R41ReleasePhase
import DGamma.L2R53Publisher
import DGamma.L2R60NativeRemovalPrefix
import DGamma.L2R65OwnerArrival
import DGamma.L2R65ChildBirth
import DGamma.L2R65OwnerFinished
import DGamma.L2R65ChildRelease
import DGamma.L2R65ReleasedEpisode
import DGamma.L2R65ChildReleaseLead
import DGamma.L2R65FreshReleaseSeed
import DGamma.L2R65RootEightTape

%default total
%unbound_implicits off

||| The first (and only) input in this production bundle is Root8.
||| Its forcing reason is the actual local Child7 release, with empty
||| prior-root history rather than a caller-supplied earlier forced root.
export
0 rootEightBundle : {start : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {provider : Fiber Nat Bool (\_ => Unit) Unit String} -> (episode : ReleasedEpisode start provider) ->
  (born : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (MkSystemState (releaseWorld (released episode)) (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells (released episode))))
    (OInsert 8 Root (publishingRoot True)) OInsertTag) ->
  OrderedForcedRootBundle (fst fixtureDictionaries) 6
    (appendTransitions (childReleaseLead episode) (nativeRemovalPrefix (childRoute (released episode)))) [] (rootEightTape born)
rootEightBundle episode born = ForcedBundleInsert 8 (publishingRoot True)
  (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 8 Root (publishingRoot True)) OInsertTag
    (earlyApplicationChecked born)) NoTransitions Refl
  (KeyReleased (freshReleaseSeed episode)) ForcedBundleEnd
