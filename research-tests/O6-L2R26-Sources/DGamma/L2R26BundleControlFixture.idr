module DGamma.L2R26BundleControlFixture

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
import DGamma.L2R23ChainWord
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality
import Decidable.Equality.Core

%default total
%unbound_implicits off

||| Native small episode reused from the genuine checked fixture, where
||| Child1 releases [True] for the first bundle root (Root3).
export
0 smallControlRelease : ReleaseEpisode Nat Bool Unit String (\key => Unit)
  (fst fixtureDictionaries) (snd fixtureDictionaries) 0 (smallComponent True) (controlState 0) (controlState 4)
smallControlRelease = MkReleaseEpisode (controlState 0) (controlState 1) (controlState 3) NoTransitions
  (MkBeginStep (smallBegin0 smallNativeExecution))
  (MoreTransitions finish (MoreTransitions retire NoTransitions)) (the Nat 1)
  (retireFiber (freshFiber (smallComponent True) (ChildOf 0))) True (smallRemove1 smallNativeExecution)
  NoLifecycleByEnd
  (ExtendedLifecycleStep finish (MoreTransitions retire NoTransitions) Refl Refl
    (ExtendedChildRetireStep retire NoTransitions 1 (freshFiber (smallComponent True) (ChildOf 0))
      Refl Refl Refl ExtendedLifecycleEnd))
  (EarlierLifeHere finish (MoreTransitions retire NoTransitions) Refl Refl)
  (InstalledStep (LAdvance 0) LFinishTag (smallFinish0 smallNativeExecution) (MoreTransitions retire NoTransitions) Refl
    (InstalledStep (ORetire 1) ORetireTag (smallRetire1 smallNativeExecution) NoTransitions Refl (InstalledEnd Refl)))
  Refl Refl Here Here
  where
    0 finish : Transition (controlState 1) (controlState 2)
    finish = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 0) LFinishTag (smallFinish0 smallNativeExecution)
    0 retire : Transition (controlState 2) (controlState 3)
    retire = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORetire 1) ORetireTag (smallRetire1 smallNativeExecution)

||| Two checked ordered native births, entirely before Root3's controls.
public export
0 smallControlBirths : Transitions (controlState 4) (controlState 6)
smallControlBirths = MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
  (OInsert 3 Root (smallComponent True)) OInsertTag (smallInsert3 smallNativeExecution))
  (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
    (OInsert 4 Root (smallComponent False)) OInsertTag (insertS barrierNativeExecution)) NoTransitions)

||| Fold the authentic earlier grant and later barrier in the birth-only
||| lane grammar, then expose the same witnesses to the CP3 control producer.
public export
0 smallControlBirthOrder : DGamma.L2R3Attached.OrderedForcedRootBundle (fst fixtureDictionaries) 0 (releaseCore smallControlRelease) [] smallControlBirths
smallControlBirthOrder = DGamma.L2R3Attached.ForcedBundleStep 3 (smallComponent True)
  (Fired {before = controlState 4} {afterState = controlState 5} (fst fixtureDictionaries) (snd fixtureDictionaries)
    (OInsert 3 Root (smallComponent True)) OInsertTag (smallInsert3 smallNativeExecution)) _ Refl
  (DGamma.L2R3Attached.KeyReleased (episodeLocalRelease smallControlRelease))
  (DGamma.L2R3Attached.ForcedBundleStep 4 (smallComponent False)
    (Fired {before = controlState 5} {afterState = controlState 6} (fst fixtureDictionaries) (snd fixtureDictionaries)
      (OInsert 4 Root (smallComponent False)) OInsertTag (insertS barrierNativeExecution)) NoTransitions Refl
    (DGamma.L2R3Attached.EarlierForcedRoot Here) DGamma.L2R3Attached.ForcedBundleEnd)

||| The generic new production adapter covers actual control ordinals
||| 6 and 7, after Root3 at 4 and its Root4 barrier at 5.
export
0 smallActualControlCoverage :
  (DGamma.CP3.AttachedBundleOccurrence Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (appendTransitions (episodePrefixTrace smallControlRelease) (appendTransitions smallControlBirths
      (bundleRootControlTrace (fst fixtureDictionaries) (snd fixtureDictionaries) 3 (retireR controlNativeExecution) (removeR controlNativeExecution))))
    (ORetire 3) 6,
   DGamma.CP3.AttachedBundleOccurrence Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (appendTransitions (episodePrefixTrace smallControlRelease) (appendTransitions smallControlBirths
      (bundleRootControlTrace (fst fixtureDictionaries) (snd fixtureDictionaries) 3 (retireR controlNativeExecution) (removeR controlNativeExecution))))
    (ORemove 3) 7)
smallActualControlCoverage = coverOwnBundleControls smallControlRelease smallControlBirths smallControlBirthOrder own installed
  (retireR controlNativeExecution) (removeR controlNativeExecution)
  (activeOwnerAfterOwnBundleControls {ne = fst fixtureDictionaries} {ke = snd fixtureDictionaries} {actor = 0} {root = 3}
    {end = controlState 6} {mid = controlState 7} {last = controlState 8} apartOwner parent Refl Refl (retireR controlNativeExecution) (removeR controlNativeExecution))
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
