module DGamma.L2R65FreshInstalledBody

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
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
import DGamma.L2R65RootEightTape

%default total
%unbound_implicits off

||| Owner6 is installed at every native boundary of the core and its
||| singleton forced suffix. This follows the actual Finish and frames the
||| assigned owner across each foreign action, not an installedness oracle.
export
0 freshInstalledBody : {start : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {provider : Fiber Nat Bool (\_ => Unit) Unit String} -> (episode : ReleasedEpisode start provider) ->
  (born : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (MkSystemState (releaseWorld (released episode)) (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells (released episode))))
    (OInsert 8 Root (publishingRoot True)) OInsertTag) ->
  InstalledTrace Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 6
    (appendTransitions (appendTransitions (childReleaseLead episode) (nativeRemovalPrefix (childRoute (released episode))))
      (rootEightTape born))
freshInstalledBody episode born = InstalledStep (OInsert 7 (ChildOf 6) (anchorComponent True)) OInsertTag
  (childInserted (birth episode)) _ (trans childStable childEndInstalled)
  (InstalledStep (LAdvance 6) LFinishTag (ownerFinished (finish episode)) _ childEndInstalled
    (InstalledStep (ORetire 7) ORetireTag (childRetired (released episode)) _ finishInstalled
      (onReleaseHead Tail (childRoute (released episode))
        (\checked, tail => InstalledStep (ORemove 7) ORemoveTag checked _ retiredInstalled
          (onReleaseBoundary (\rest => Body (appendTransitions (nativeRemovalPrefix rest) (rootEightTape born))) tail
            (\_ => rootInstalled (trans (sym (frame (ORemove 7) sixSeven releaseSource releaseTarget ORemoveTag checked)) retiredInstalled)))))))
  where
    releaseSource, releaseTarget : SystemState Nat Bool (\_ => Unit) Unit String
    releaseSource = MkSystemState (releaseWorld (released episode)) (releaseCells (released episode))
    releaseTarget = MkSystemState (releaseWorld (released episode))
      (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells (released episode)))

    0 Body : {first, last : SystemState Nat Bool (\_ => Unit) Unit String} -> Transitions first last -> Type
    Body = InstalledTrace Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 6

    0 Tail : ReleaseRoute {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
      (fst fixtureDictionaries) (snd fixtureDictionaries) (releaseWorld (released episode)) (releaseCells (released episode))
      [7] [] releaseTarget -> Type
    Tail route = Body (appendTransitions (nativeRemovalPrefix route) (rootEightTape born))

    0 sixSeven : Not (the Nat 6 = 7)
    sixSeven Refl impossible

    0 sixEight : Not (the Nat 6 = 8)
    sixEight Refl impossible

    0 frame : (action : Action Nat Bool (\_ => Unit) Unit String) -> (0 apart : Not (6 = actionOwner action)) ->
      (before, after : SystemState Nat Bool (\_ => Unit) Unit String) -> (tag : RuleTag) ->
      (0 ran : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} action before = Just (tag, after)) ->
      installedAt @{fst fixtureDictionaries} 6 before = installedAt @{fst fixtureDictionaries} 6 after
    frame action apart before after tag ran = foreignInstalledStable (fst fixtureDictionaries) (snd fixtureDictionaries)
      6 action apart before after tag (checkedActionProjects (fst fixtureDictionaries) (snd fixtureDictionaries) action before after tag ran)

    0 childEndInstalled : installedAt @{fst fixtureDictionaries} 6 (childBorn (birth episode)) = True
    childEndInstalled = lAdvanceStartsInstalled (fst fixtureDictionaries) (snd fixtureDictionaries) 6
      (childBorn (birth episode)) (finishEnd (finish episode)) LFinishTag
      (checkedActionProjects (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 6)
        (childBorn (birth episode)) (finishEnd (finish episode)) LFinishTag (ownerFinished (finish episode)))

    0 childStable : installedAt @{fst fixtureDictionaries} 6 (earlyApplicationFinal (opening episode)) =
      installedAt @{fst fixtureDictionaries} 6 (childBorn (birth episode))
    childStable = frame (OInsert 7 (ChildOf 6) (anchorComponent True)) sixSeven
      (earlyApplicationFinal (opening episode)) (childBorn (birth episode)) OInsertTag (childInserted (birth episode))

    0 activeInstalled : (row : Fiber Nat Bool (\_ => Unit) Unit String) ->
      (0 active : isActive (fiberLifecycle row) = True) -> installed (fiberLifecycle row) = True
    activeInstalled (MkFiber _ _ _ _ (Inactive _)) Refl impossible
    activeInstalled (MkFiber _ _ _ _ (Reloading _ _ _)) Refl impossible
    activeInstalled (MkFiber _ _ _ _ (Active _ _)) _ = Refl
    activeInstalled (MkFiber _ _ _ _ (Unloading _ _ _)) Refl impossible

    0 finishInstalled : installedAt @{fst fixtureDictionaries} 6 (finishEnd (finish episode)) = True
    finishInstalled = trans (installedAtFound (fst fixtureDictionaries) 6 (finishEnd (finish episode))
      (activeOwnerRow (finish episode)) (ownerReached (finish episode)))
      (activeInstalled (activeOwnerRow (finish episode)) (ownerIsActive (finish episode)))

    0 retiredInstalled : installedAt @{fst fixtureDictionaries} 6 releaseSource = True
    retiredInstalled = trans (sym (frame (ORetire 7) sixSeven (finishEnd (finish episode)) releaseSource ORetireTag
      (childRetired (released episode)))) finishInstalled

    0 rootInstalled : (0 before : installedAt @{fst fixtureDictionaries} 6 releaseTarget = True) -> Body (rootEightTape born)
    rootInstalled before = InstalledStep (OInsert 8 Root (publishingRoot True)) OInsertTag (earlyApplicationChecked born)
      NoTransitions before (InstalledEnd (trans (sym (frame (OInsert 8 Root (publishingRoot True)) sixEight releaseTarget
        (earlyApplicationFinal born) OInsertTag (earlyApplicationChecked born))) before))
