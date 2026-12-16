module DGamma.L2R67OwnerSixCoreFinish

import DGamma.CP3
import DGamma.CP5ActorLifecycleOnlyExtended
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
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
import DGamma.Metatheory
import Data.DPair
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the checked Finish in the actual opened core, specifying its
||| native rule tag (not only LAdvance) and exact relative ordinal 1.
export
0 ownerSixCoreFinish : {start : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {provider : Fiber Nat Bool (\_ => Unit) Unit String} -> (episode : ReleasedEpisode start provider) ->
  (located : LocatedActionOccurrence (LAdvance 6)
    (appendTransitions (childReleaseLead episode) (nativeRemovalPrefix (childRoute (released episode)))) **
    (locatedActionOrdinal located = 1, transitionTag (locatedTransition located) = LFinishTag))
ownerSixCoreFinish episode =
  (MkLocatedActionOccurrence (childBorn (birth episode)) (finishEnd (finish episode))
    (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
      (OInsert 7 (ChildOf 6) (anchorComponent True)) OInsertTag (childInserted (birth episode))) NoTransitions)
    (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 6) LFinishTag (ownerFinished (finish episode)))
    (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
      (ORetire 7) ORetireTag (childRetired (released episode))) (nativeRemovalPrefix (childRoute (released episode))))
    Refl Refl ** (Refl, Refl))
