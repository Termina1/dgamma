module DGamma.L2R86ThreeProvisionGuard

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R76FourCutRemove
import DGamma.L2R77NativeChildRetireSnapshot
import DGamma.L2R85FourCutProvisionGuard
import DGamma.L2R86ReplaceKeepsProvisionScan

%default total
%unbound_implicits off

||| Carry the late Root's provision permission backward through exactly the
||| authentic Child5 Retire, which changes no declaration.
export
0 threeProvisionGuard :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) -> (four : MixedPacketCut actual (FS (FS (FS FZ)))) ->
  provisionsDisjointFrom @{snd fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
    {value = \_ => Unit} (componentProvisions (passageComponent (reachedPassage actual)))
      (bindings (registry (oldFamily actual 3))) = True
threeProvisionGuard actual four = restore (oldFamily actual 3) (retireSource (passageOldPacket (reachedPassage actual)))
  (trans (sym (cong scan (cong snapshotBindings retireShape)))
    (trans (cong (\source => scan (bindings (registry source))) (sym (mkDPairInjectiveFst (fourCutRemove actual four))))
      (fourCutProvisionGuard actual four)))
  where
    scan : List (Binding Nat (FiberAt Nat Bool (\_ => Unit) Unit String)) -> Bool
    scan = provisionsDisjointFrom @{snd fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
      {value = \_ => Unit} (componentProvisions (passageComponent (reachedPassage actual)))

    0 retireShape : runtimeSnapshot (oldFamily actual 4) = MkRuntimeSnapshot (worldState (oldFamily actual 3))
      (replaceEntries @{fst fixtureDictionaries} 5 (retireFiber (freshFiber (smallComponent False) (ChildOf 2)))
        (bindings (registry (oldFamily actual 3))))
    retireShape = nativeChildRetireSnapshot (Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
      (ORetire 5) ORetireTag (retireEdge (passageOldPacket (reachedPassage actual)))) Refl
      (retireSource (passageOldPacket (reachedPassage actual)))

    0 restore : (source : SystemState Nat Bool (\_ => Unit) Unit String) ->
      (0 found : lookupFiber @{fst fixtureDictionaries} 5 (registry source) = Just (freshFiber (smallComponent False) (ChildOf 2))) ->
      (0 allowed : scan (replaceEntries @{fst fixtureDictionaries} 5 (retireFiber (freshFiber (smallComponent False) (ChildOf 2)))
        (bindings (registry source))) = True) -> scan (bindings (registry source)) = True
    restore (MkSystemState _ (MkCoeffectContext rows _)) found allowed =
      trans (sym (replaceKeepsProvisionScan (fst fixtureDictionaries) (snd fixtureDictionaries) 5
        (componentProvisions (passageComponent (reachedPassage actual))) (freshFiber (smallComponent False) (ChildOf 2))
        (retireFiber (freshFiber (smallComponent False) (ChildOf 2))) rows found Refl)) allowed
