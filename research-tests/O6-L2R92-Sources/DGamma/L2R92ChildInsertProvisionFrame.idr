module DGamma.L2R92ChildInsertProvisionFrame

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
import DGamma.L2R14ActionShapes
import DGamma.L2R15NativeInsertShape
import DGamma.L2R92EmptyChildRightOverlap

%default total
%unbound_implicits off

||| The original checked Child5 Insert prepends its fresh empty-declaration
||| row. Read those ordered rows from the native insertion, not from replay.
export
0 childInsertProvisionFrame : (states : Nat -> SystemState Nat Bool (\_ => Unit) Unit String) ->
  (old : CoreNativePacket states) -> (comp : Component Bool (\_ => Unit) Unit String) ->
  rootDeclaredProvisionsFree Nat Bool Unit String (\_ => Unit) (snd fixtureDictionaries) comp (states 1) =
  rootDeclaredProvisionsFree Nat Bool Unit String (\_ => Unit) (snd fixtureDictionaries) comp (states 0)
childInsertProvisionFrame states old comp = trans (cong scan rowsAfter)
  (cong (\ok => ok && scan (bindings (registry (states 0)))) (cong not (emptyChildRightOverlap (componentProvisions comp))))
  where
    0 scan : List (Binding Nat (FiberAt Nat Bool (\_ => Unit) Unit String)) -> Bool
    scan = provisionsDisjointFrom @{snd fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
      {value = \_ => Unit} (componentProvisions comp)

    0 rowsAfter : bindings (registry (states 1)) = Bind 5 (freshFiber (smallComponent False) (ChildOf 2)) :: bindings (registry (states 0))
    rowsAfter = cong snapshotBindings (nativeActionShapeSnapshot (states 1) (insertEdge old)
      (nativeInsertShape (fst fixtureDictionaries) (snd fixtureDictionaries) 5 (ChildOf 2) (smallComponent False)
        (states 0) (states 1) OInsertTag (insertEdge old)))
