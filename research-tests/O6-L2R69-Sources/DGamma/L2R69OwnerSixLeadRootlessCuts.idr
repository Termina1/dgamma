module DGamma.L2R69OwnerSixLeadRootlessCuts

import DGamma.CP3
import DGamma.CP5ActorLifecycleOnlyExtended
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30LeafFrames
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R32PhysicalCuts
import DGamma.L2R32RouteBirths
import DGamma.L2R41ReleasePhase
import DGamma.L2R60NativeRemovalPrefix
import DGamma.L2R65ChildBirth
import DGamma.L2R65ChildRelease
import DGamma.L2R65ChildReleaseLead
import DGamma.L2R65OwnerArrival
import DGamma.L2R65OwnerFinished
import DGamma.L2R65ReleasedEpisode
import DGamma.L2R66RootBirthNames
import DGamma.L2R69RootlessCuts
import DGamma.Metatheory
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Owner6's actual Begin and the three-edge Child7 lead contain no
||| root inserts. In particular the yielded registration is ChildOf 6.
export
0 ownerSixLeadRootlessCuts : {initial, start : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {provider : Fiber Nat Bool (\_ => Unit) Unit String} -> (episode : ReleasedEpisode start provider) ->
  (prior : Transitions initial (ownerBorn (arrival episode))) ->
  NativeCutFacts (RootBirthAtCut (fst fixtureDictionaries) (snd fixtureDictionaries)) prior
    (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 6) LBeginTag
      (earlyApplicationChecked (opening episode))) (childReleaseLead episode))
ownerSixLeadRootlessCuts episode prior = rootlessCuts (fst fixtureDictionaries) (snd fixtureDictionaries) prior
  (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 6) LBeginTag
    (earlyApplicationChecked (opening episode))) (childReleaseLead episode)) Refl
