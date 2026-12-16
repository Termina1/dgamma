module DGamma.L2R92RemoveProvisionFrame

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R76NativeChildRemoveSnapshot
import DGamma.L2R92DeleteKeepsProvisionScan
import DGamma.L2R92EmptyChildRightOverlap

%default total
%unbound_implicits off

||| Equality of provision observations across the actual original Remove.
||| The row comes from removeSource; the successor rows come from the
||| checked Remove snapshot, not by normalizing the evaluator.
export
0 removeProvisionFrame : (states : Nat -> SystemState Nat Bool (\_ => Unit) Unit String) ->
  (old : CoreNativePacket states) -> (comp : Component Bool (\_ => Unit) Unit String) ->
  rootDeclaredProvisionsFree Nat Bool Unit String (\_ => Unit) (snd fixtureDictionaries) comp (states 5) =
  rootDeclaredProvisionsFree Nat Bool Unit String (\_ => Unit) (snd fixtureDictionaries) comp (states 4)
removeProvisionFrame states old comp = trans (cong scan rowsAfter)
  (deleteKeepsProvisionScan (fst fixtureDictionaries) (snd fixtureDictionaries) 5 (componentProvisions comp)
    (retireFiber (freshFiber (smallComponent False) (ChildOf 2))) (bindings (registry (states 4)))
    (lookupFiberEntries (fst fixtureDictionaries) 5 (retireFiber (freshFiber (smallComponent False) (ChildOf 2)))
      (registry (states 4)) (removeSource old))
    (cong not (emptyChildRightOverlap (componentProvisions comp))))
  where
    0 scan : List (Binding Nat (FiberAt Nat Bool (\_ => Unit) Unit String)) -> Bool
    scan = provisionsDisjointFrom @{snd fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
      {value = \_ => Unit} (componentProvisions comp)

    0 rowsAfter : bindings (registry (states 5)) = deleteEntries @{fst fixtureDictionaries} 5 (bindings (registry (states 4)))
    rowsAfter = cong snapshotBindings (nativeChildRemoveSnapshot
      (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORemove 5) ORemoveTag (removeEdge old)) Refl)
