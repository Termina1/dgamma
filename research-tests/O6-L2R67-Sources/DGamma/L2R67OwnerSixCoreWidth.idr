module DGamma.L2R67OwnerSixCoreWidth

import DGamma.CP3
import DGamma.CP5ActorLifecycleOnlyExtended
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R18ReleaseInterval
import DGamma.L2R30LeafFrames
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R41ReleasePhase
import DGamma.L2R60NativeRemovalPrefix
import DGamma.L2R65ChildBirth
import DGamma.L2R65ChildRelease
import DGamma.L2R65ChildReleaseLead
import DGamma.L2R65OwnerArrival
import DGamma.L2R65OwnerFinished
import DGamma.L2R65ReleasedEpisode
import DGamma.L2R67SingletonRemoval
import DGamma.Metatheory
import Data.DPair
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Three reached lead edges and the actual singleton release give the
||| width of this indexed core, without inspecting its reached states.
export
0 ownerSixCoreWidth : {start : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {provider : Fiber Nat Bool (\_ => Unit) Unit String} -> (episode : ReleasedEpisode start provider) ->
  transitionCount (appendTransitions (childReleaseLead episode) (nativeRemovalPrefix (childRoute (released episode)))) = 4
ownerSixCoreWidth episode = trans (releaseAppendCount (childReleaseLead episode) (nativeRemovalPrefix (childRoute (released episode))))
  (cong (3 +) (cong transitionCount (snd (DPair.snd (singletonRemoval (childRoute (released episode)))))))
