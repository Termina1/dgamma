module DGamma.L2R27ControlExercise

import Builtin
import Prelude.Basics
import Prelude.EqOrd
import Prelude.Interfaces
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4ProgressNoDeadlock
import DGamma.CP5ActorLifecycleOnlyExtended
import DGamma.L2R2SmallStates
import DGamma.L2R2SmallExecution
import DGamma.L2R3Attached
import DGamma.L2R3BarrierStates
import DGamma.L2R3BarrierExecution
import DGamma.L2R7ControlStates
import DGamma.L2R7ControlExecution
import DGamma.L2R10OrdinalData
import DGamma.L2R18HistoryCut
import DGamma.L2R20RetireScans
import DGamma.L2R21Episode
import DGamma.L2R26BundleControls
import DGamma.L2R26BundleControlFixture
import DGamma.L2R26StableActivity
import DGamma.L2R27FreshControlPair
import DGamma.L2R23ChainWord
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality
import Decidable.Equality.Core

%default total
%unbound_implicits off

||| Source observations at the exact end of the earlier R26 birth slice:
||| a fresh, inactive Root3 whose declaration has no child in this registry.
export
0 smallFreshSourceFacts :
  (registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} (controlState 6) = True,
   lookupFiber @{fst fixtureDictionaries} 3 (registry (controlState 6)) = Just (freshFiber (smallComponent True) Root),
   hasChild {name = Nat} {key = Bool} {value = \key => Unit} {world = Unit} {error = String}
     @{fst fixtureDictionaries} 3 (registry (controlState 6)) = False)
smallFreshSourceFacts = (Refl, Refl, Refl)

||| Literal restriction to the earlier R26 source: construct the target
||| registries directly from *that source* and verify both outcomes of
||| checked evaluation. No previously supplied Retire/Remove check is used.
public export
0 smallSourceControlPair : FreshRootControlPair Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries)
  (snd fixtureDictionaries) 3 (smallComponent True) (controlState 6)
smallSourceControlPair = MkFreshRootControlPair mid last Refl Refl Refl Refl
  where
    midReg : Registry Nat Bool (\key => Unit) Unit String
    midReg = replaceBinding @{fst fixtureDictionaries} 3 (retireFiber (freshFiber (smallComponent True) Root))
      (registry (controlState 6))
    mid : SystemState Nat Bool (\key => Unit) Unit String
    mid = MkSystemState (worldState (controlState 6)) midReg
    last : SystemState Nat Bool (\key => Unit) Unit String
    last = MkSystemState (worldState mid) (deleteBinding @{fst fixtureDictionaries} 3 midReg)

||| Same earlier R26 small-bundle source, but supply only source data. The
||| pair's states belong to the result; neither historical control equation
||| nor an equality to an independently rebuilt terminal state is supplied.
export
0 smallProducedControlCoverage :
  (pair : FreshRootControlPair Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries)
    (snd fixtureDictionaries) 3 (smallComponent True) (controlState 6) **
   (DGamma.CP3.AttachedBundleOccurrence Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
      (appendTransitions (episodePrefixTrace smallControlRelease) (appendTransitions smallControlBirths
        (bundleRootControlTrace (fst fixtureDictionaries) (snd fixtureDictionaries) 3 (retireNativeCheck pair) (removeNativeCheck pair))))
      (ORetire 3) (transitionCount (episodePrefixTrace smallControlRelease) + transitionCount smallControlBirths),
    DGamma.CP3.AttachedBundleOccurrence Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
      (appendTransitions (episodePrefixTrace smallControlRelease) (appendTransitions smallControlBirths
        (bundleRootControlTrace (fst fixtureDictionaries) (snd fixtureDictionaries) 3 (retireNativeCheck pair) (removeNativeCheck pair))))
      (ORemove 3) (transitionCount (episodePrefixTrace smallControlRelease) + S (transitionCount smallControlBirths))))
smallProducedControlCoverage = (smallSourceControlPair **
  coverOwnBundleControls smallControlRelease smallControlBirths smallControlBirthOrder own installed
    (retireNativeCheck smallSourceControlPair) (removeNativeCheck smallSourceControlPair)
    (activityFromObservedBinding (fst fixtureDictionaries) 0 (removedCut smallSourceControlPair) parent
      (snd (foreignBindingThroughControlPair (fst fixtureDictionaries) 0 parent apartOwner Refl smallSourceControlPair)) Refl))
  where
    0 apartRoot : Not (the Nat 3 = 4)
    apartRoot Refl impossible
    0 apartOwner : Not (the Nat 0 = 3)
    apartOwner Refl impossible
    0 parent : Fiber Nat Bool (\key => Unit) Unit String
    parent = setFiberLifecycle (freshFiber (smallComponent False) Root) (Active id EmptyView)
    0 own : BundleOwnedBirth Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) 0 3 (smallComponent True) smallControlBirthOrder
    own = ownBundleBirthAtHead 3 (smallComponent True)
      (Fired {before = controlState 4} {afterState = controlState 5} (fst fixtureDictionaries) (snd fixtureDictionaries)
        (OInsert 3 Root (smallComponent True)) OInsertTag (smallInsert3 smallNativeExecution)) Refl
      (DGamma.L2R3Attached.KeyReleased (episodeLocalRelease smallControlRelease))
      (DGamma.L2R3Attached.ForcedBundleStep 4 (smallComponent False)
        (Fired {before = controlState 5} {afterState = controlState 6} (fst fixtureDictionaries) (snd fixtureDictionaries)
          (OInsert 4 Root (smallComponent False)) OInsertTag (insertS barrierNativeExecution)) NoTransitions Refl
        (DGamma.L2R3Attached.EarlierForcedRoot Here) DGamma.L2R3Attached.ForcedBundleEnd) [apartRoot]
    0 installed : InstalledTrace Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 0 smallControlBirths
    installed = InstalledStep (OInsert 3 Root (smallComponent True)) OInsertTag (smallInsert3 smallNativeExecution) _ Refl
      (InstalledStep (OInsert 4 Root (smallComponent False)) OInsertTag (insertS barrierNativeExecution) NoTransitions Refl (InstalledEnd Refl))
