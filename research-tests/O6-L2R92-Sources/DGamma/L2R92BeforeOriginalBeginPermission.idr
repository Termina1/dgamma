module DGamma.L2R92BeforeOriginalBeginPermission

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionSelectedForeignLifecycleBegin
import DGamma.CP4RuntimeBindings
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R15OperationSnapshots
import DGamma.L2R86OriginalBeginPlan
import DGamma.L2R86ProvisionBeforeWrite

%default total
%unbound_implicits off

||| Pull permission back through the actual original Begin. The plan
||| provides the row, declaration-preserving write and reached target.
export
0 beforeOriginalBeginPermission : (states : Nat -> SystemState Nat Bool (\_ => Unit) Unit String) ->
  (old : CoreNativePacket states) -> (comp : Component Bool (\_ => Unit) Unit String) ->
  (0 allowed : rootDeclaredProvisionsFree Nat Bool Unit String (\_ => Unit) (snd fixtureDictionaries) comp (states 2) = True) ->
  rootDeclaredProvisionsFree Nat Bool Unit String (\_ => Unit) (snd fixtureDictionaries) comp (states 1) = True
beforeOriginalBeginPermission states old comp allowed = case originalBeginPlan states old of
  (_ ** (found, MkForeignBeginPlanView {component} {parent} {table} view ownerShape _ _ reached)) =>
    provisionBeforeWrite (fst fixtureDictionaries) (snd fixtureDictionaries) 2 (componentProvisions comp)
      (MkFiber component parent False table (Inactive Nothing))
      (MkFiber component parent False table (Reloading (componentProgram component) id view))
      (states 1) (states 2) (trans found (cong Just ownerShape)) Refl
      (cong snapshotBindings (trans (cong runtimeSnapshot (sym reached))
        (nativeReplaceSnapshot (fst fixtureDictionaries) 2
          (MkFiber component parent False table (Reloading (componentProgram component) id view))
          (worldState (states 1)) (registry (states 1))))) allowed
