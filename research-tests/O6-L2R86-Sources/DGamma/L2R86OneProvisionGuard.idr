module DGamma.L2R86OneProvisionGuard

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4DeletionSelectedForeignLifecycleBegin
import DGamma.CP4RuntimeBindings
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R15OperationSnapshots
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R86OriginalBeginPlan
import DGamma.L2R86ProvisionBeforeWrite
import DGamma.L2R86TwoProvisionGuard

%default total
%unbound_implicits off

||| Carry original k=2 permission behind the actual Begin replacement.
||| Its owner declaration is unchanged by the verified Reloading write.
export
0 oneProvisionGuard :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) -> (four : MixedPacketCut actual (FS (FS (FS FZ)))) ->
  provisionsDisjointFrom @{snd fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
    {value = \_ => Unit} (componentProvisions (passageComponent (reachedPassage actual)))
      (bindings (registry (oldFamily actual 1))) = True
oneProvisionGuard actual four = case originalBeginPlan (oldFamily actual) (passageOldPacket (reachedPassage actual)) of
  (_ ** (found, MkForeignBeginPlanView {component} {parent} {table} view ownerShape _ _ reached)) =>
    provisionBeforeWrite (fst fixtureDictionaries) (snd fixtureDictionaries) 2
      (componentProvisions (passageComponent (reachedPassage actual)))
      (MkFiber component parent False table (Inactive Nothing))
      (MkFiber component parent False table (Reloading (componentProgram component) id view))
      (oldFamily actual 1) (oldFamily actual 2) (trans found (cong Just ownerShape)) Refl
      (cong snapshotBindings (trans (cong runtimeSnapshot (sym reached))
        (nativeReplaceSnapshot (fst fixtureDictionaries) 2
          (MkFiber component parent False table (Reloading (componentProgram component) id view))
          (worldState (oldFamily actual 1)) (registry (oldFamily actual 1)))))
      (twoProvisionGuard actual four)
