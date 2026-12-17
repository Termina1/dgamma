module DGamma.L2R70SkipFreshHistory

import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R41ReleasePhase
import DGamma.L2R60NativeRemovalPrefix
import DGamma.L2R65ChildBirth
import DGamma.L2R65ChildRelease
import DGamma.L2R65ChildReleaseLead
import DGamma.L2R65FreshRootHistory
import DGamma.L2R65OwnerArrival
import DGamma.L2R65OwnerFinished
import DGamma.L2R65ReleasedEpisode
import DGamma.L2R65YieldingOwner
import DGamma.L2R70LifecycleInternal
import DGamma.L2R70ChildControlInternal
import DGamma.L2R70SkipChildRemove

%default total
%unbound_implicits off

||| Skip all five native edges between the external Root6 and Root8
||| inputs. The Retire and Remove use their own Child7 source reads.
export
0 skipFreshHistory : {start, end, a, b : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {provider : Fiber Nat Bool (\_ => Unit) Unit String} -> (episode : ReleasedEpisode start provider) ->
  (tail : Transitions (MkSystemState (releaseWorld (released episode))
    (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells (released episode)))) end) ->
  {0 other : Transitions a b} -> SameExternalOrchestration (fst fixtureDictionaries) tail other ->
  SameExternalOrchestration (fst fixtureDictionaries) (appendTransitions (freshRootHistory episode) tail) other
skipFreshHistory episode tail rest = SkipLeftInternal begin _ (lifecycleInternal (fst fixtureDictionaries) begin Refl)
  (SkipLeftInternal insertChild _ insertInternal
    (SkipLeftInternal finishOwner _ (lifecycleInternal (fst fixtureDictionaries) finishOwner Refl)
      (SkipLeftInternal retireChild _
        (childControlInternal (fst fixtureDictionaries) retireChild 7 6 (freshFiber (anchorComponent True) (ChildOf 6))
          (childAfterFinish (finish episode)) Refl (Left Refl))
        (skipChildRemove (childRoute (released episode)) (childReady (released episode)) tail rest))))
  where
    0 begin : Transition (ownerBorn (arrival episode)) (earlyApplicationFinal (opening episode))
    begin = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 6) LBeginTag (earlyApplicationChecked (opening episode))

    0 insertChild : Transition (earlyApplicationFinal (opening episode)) (childBorn (birth episode))
    insertChild = Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
      (OInsert 7 (ChildOf 6) (anchorComponent True)) OInsertTag (childInserted (birth episode))

    0 insertInternal : RootOrchestrationStep (fst fixtureDictionaries) insertChild -> Void
    insertInternal (RootInsertStep label) = case label of Refl impossible
    insertInternal (RootRetireStep _ _ _ label) = case label of Refl impossible
    insertInternal (RootRemoveStep _ _ _ label) = case label of Refl impossible

    0 finishOwner : Transition (childBorn (birth episode)) (finishEnd (finish episode))
    finishOwner = Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
      (LAdvance 6) LFinishTag (ownerFinished (finish episode))

    0 retireChild : Transition (finishEnd (finish episode))
      (the (SystemState Nat Bool (\_ => Unit) Unit String)
        (MkSystemState (releaseWorld (released episode)) (releaseCells (released episode))))
    retireChild = Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
      (ORetire 7) ORetireTag (childRetired (released episode))
