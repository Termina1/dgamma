module DGamma.L2R65FreshReleaseSeed

import Data.List
import Data.List.Elem
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30LeafFrames
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R41ReleasePhase
import DGamma.L2R53Publisher
import DGamma.L2R60NativeRemovalPrefix
import DGamma.L2R64RouteReleaseSeed
import DGamma.L2R65OwnerArrival
import DGamma.L2R65ChildBirth
import DGamma.L2R65OwnerFinished
import DGamma.L2R65ChildRelease
import DGamma.L2R65ReleasedEpisode
import DGamma.L2R65ChildReleaseLead
import DGamma.L2R65ReleasedLeafExact

%default total
%unbound_implicits off

||| Use L2R64 C02 at the exact Child7 Remove from this new episode.
||| The overlap refers to the removed child, never the older Root4.
export
0 freshReleaseSeed : {start : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {provider : Fiber Nat Bool (\_ => Unit) Unit String} -> (episode : ReleasedEpisode start provider) ->
  AttachedRelease Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) 6
    (appendTransitions (childReleaseLead episode) (nativeRemovalPrefix (childRoute (released episode)))) (publishingRoot True)
freshReleaseSeed episode = routeReleaseSeed (fst fixtureDictionaries) (snd fixtureDictionaries) 6 7
  (releaseWorld (released episode)) (releaseCells (released episode)) (publishingRoot True) (childReady (released episode))
  (childReleaseLead episode) (childRoute (released episode)) True declares Here
  where
    0 declares : Elem True (dependencies (componentProvisions (fiberComponent (leafFiber (childReady (released episode))))))
    declares = replace {p = \row => Elem True (dependencies (componentProvisions (fiberComponent row)))}
      (sym (releasedLeafExact (released episode))) Here
