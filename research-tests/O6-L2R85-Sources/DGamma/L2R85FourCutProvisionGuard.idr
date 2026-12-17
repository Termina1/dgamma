module DGamma.L2R85FourCutProvisionGuard

import Data.List
import Data.Fin
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R13PacketEndpointTransport
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R76FourCutRemoveStep
import DGamma.L2R76FourCutRetired
import DGamma.L2R76NativeChildRemoveSnapshot
import DGamma.L2R85CheckedInsertGuards
import DGamma.L2R85RestoreProvisionCheck

%default total
%unbound_implicits off

||| The late checked Root guards the actual original post-Remove rows.
||| Pull that provision scan back over the removed, provision-free Child5.
export
0 fourCutProvisionGuard :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) -> (cut : MixedPacketCut actual (FS (FS (FS FZ)))) ->
  provisionsDisjointFrom @{snd fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
    {value = \_ => Unit} (componentProvisions (passageComponent (reachedPassage actual)))
      (bindings (registry (segmentState cut))) = True
fourCutProvisionGuard actual cut = restore (segmentState cut) (fourCutRetired actual cut)
  (trans (sym (cong scan (cong snapshotBindings (nativeChildRemoveSnapshot
    (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORemove 5) ORemoveTag
      (fourCutRemoveStep actual cut)) Refl))))
    (snd (checkedInsertGuards (fst fixtureDictionaries) (snd fixtureDictionaries)
      (passageRoot (reachedPassage actual)) Root (passageComponent (reachedPassage actual))
      (oldFamily actual 5) (lateRootState (restoredSquare actual)) (nativeLateRoot (restoredSquare actual)))))
  where
    scan : List (Binding Nat (FiberAt Nat Bool (\_ => Unit) Unit String)) -> Bool
    scan = provisionsDisjointFrom @{snd fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit}
      {error = String} {value = \_ => Unit} (componentProvisions (passageComponent (reachedPassage actual)))

    0 emptyRight : (keys : List Bool) -> any (\k => elemDec @{snd fixtureDictionaries} k []) keys = False
    emptyRight [] = Refl
    emptyRight (_ :: tail) = emptyRight tail

    0 restore : (state : SystemState Nat Bool (\_ => Unit) Unit String) ->
      (0 found : lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
        {value = \_ => Unit} 5 (registry state) = Just (retireFiber (freshFiber (smallComponent False) (ChildOf 2)))) ->
      (0 afterDelete : scan (deleteEntries @{fst fixtureDictionaries} 5 (bindings (registry state))) = True) ->
      scan (bindings (registry state)) = True
    restore (MkSystemState _ (MkCoeffectContext rows _)) found afterDelete =
      restoreProvisionCheck (fst fixtureDictionaries) (snd fixtureDictionaries) 5
        (componentProvisions (passageComponent (reachedPassage actual)))
        (retireFiber (freshFiber (smallComponent False) (ChildOf 2))) rows found
        (cong not (emptyRight (dependencies (componentProvisions (passageComponent (reachedPassage actual)))))) afterDelete
