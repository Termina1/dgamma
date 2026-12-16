module DGamma.L2R92RetireProvisionFrame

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
import DGamma.L2R77NativeChildRetireSnapshot
import DGamma.L2R86ReplaceKeepsProvisionScan

%default total
%unbound_implicits off

||| The actual Child5 retirement updates its row but not its declaration.
export
0 retireProvisionFrame : (states : Nat -> SystemState Nat Bool (\_ => Unit) Unit String) ->
  (old : CoreNativePacket states) -> (comp : Component Bool (\_ => Unit) Unit String) ->
  rootDeclaredProvisionsFree Nat Bool Unit String (\_ => Unit) (snd fixtureDictionaries) comp (states 4) =
  rootDeclaredProvisionsFree Nat Bool Unit String (\_ => Unit) (snd fixtureDictionaries) comp (states 3)
retireProvisionFrame states old comp = trans (cong scan rowsAfter)
  (replaceKeepsProvisionScan (fst fixtureDictionaries) (snd fixtureDictionaries) 5 (componentProvisions comp)
    (freshFiber (smallComponent False) (ChildOf 2)) (retireFiber (freshFiber (smallComponent False) (ChildOf 2)))
    (bindings (registry (states 3)))
    (lookupFiberEntries (fst fixtureDictionaries) 5 (freshFiber (smallComponent False) (ChildOf 2))
      (registry (states 3)) (retireSource old)) Refl)
  where
    0 scan : List (Binding Nat (FiberAt Nat Bool (\_ => Unit) Unit String)) -> Bool
    scan = provisionsDisjointFrom @{snd fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
      {value = \_ => Unit} (componentProvisions comp)

    0 rowsAfter : bindings (registry (states 4)) = replaceEntries @{fst fixtureDictionaries} 5
      (retireFiber (freshFiber (smallComponent False) (ChildOf 2))) (bindings (registry (states 3)))
    rowsAfter = cong snapshotBindings (nativeChildRetireSnapshot
      (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORetire 5) ORetireTag (retireEdge old)) Refl
      (retireSource old))
