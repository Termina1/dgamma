module DGamma.L2R67OwnerSixExtended

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.CP5ActorLifecycleOnlyExtended
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30LeafFrames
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

||| Recognize the four actual reached core edges in the L2R6 research
||| grammar. Read both child controls at their native source rows.
export
0 ownerSixExtended : {start : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {provider : Fiber Nat Bool (\_ => Unit) Unit String} -> (episode : ReleasedEpisode start provider) ->
  ActorLifecycleOnlyExtended (fst fixtureDictionaries) 6
    (appendTransitions (childReleaseLead episode) (nativeRemovalPrefix (childRoute (released episode))))
ownerSixExtended episode = ExtendedYieldedRegistrationStep childEdge _ Refl
  (ExtendedLifecycleStep finishEdge _ Refl Refl
    (ExtendedChildRetireStep retireEdge _ 7 (freshFiber (anchorComponent True) (ChildOf 6))
      (childAfterFinish (finish episode)) Refl Refl removeCore))
  where
    childEdge : Transition (earlyApplicationFinal (opening episode)) (childBorn (birth episode))
    childEdge = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 7 (ChildOf 6) (anchorComponent True))
      OInsertTag (childInserted (birth episode))

    finishEdge : Transition (childBorn (birth episode)) (finishEnd (finish episode))
    finishEdge = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 6) LFinishTag (ownerFinished (finish episode))

    retireEdge : Transition (finishEnd (finish episode)) (MkSystemState (releaseWorld (released episode)) (releaseCells (released episode)))
    retireEdge = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORetire 7) ORetireTag (childRetired (released episode))

    0 removeCore : ActorLifecycleOnlyExtended (fst fixtureDictionaries) 6 (nativeRemovalPrefix (childRoute (released episode)))
    removeCore = onReleaseHead (\route => ActorLifecycleOnlyExtended (fst fixtureDictionaries) 6 (nativeRemovalPrefix route))
      (childRoute (released episode)) (\checked, tail => ExtendedChildRemoveStep
        (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORemove 7) ORemoveTag checked)
        (nativeRemovalPrefix tail) 7 (leafFiber (childReady (released episode))) (leafFound (childReady (released episode)))
        (leafParent (childReady (released episode))) Refl
        (onReleaseBoundary (\rest => ActorLifecycleOnlyExtended (fst fixtureDictionaries) 6 (nativeRemovalPrefix rest))
          tail (\_ => ExtendedLifecycleEnd)))
