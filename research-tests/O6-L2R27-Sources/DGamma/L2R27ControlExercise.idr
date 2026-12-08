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
