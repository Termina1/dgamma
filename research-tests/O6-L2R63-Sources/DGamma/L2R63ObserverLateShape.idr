module DGamma.L2R63ObserverLateShape

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP4RuntimeBindings
import DGamma.CP4ProgressNoDeadlock
import DGamma.L2R10OrdinalData
import DGamma.L2R14ActionShapes
import DGamma.L2R21DependentProgram
import DGamma.L2R24SingletonFinish
import DGamma.L2R63NoRegistrationObserver
import DGamma.L2R63SingletonOpened
import DGamma.L2R63ObserverCut
import DGamma.L2R63ObserverBeginShape
import DGamma.L2R63ObserverEffectRun
import DGamma.L2R63ObserverPhysicalFinish
import DGamma.L2R63ObserverLateRaw

%default total
%unbound_implicits off

||| Produce the real late Root5 checked edge at the reached old Finish,
||| including its exact ordered fresh-head shape and tag.
export
0 observerLateShape : (ran : ObserverEffectRun) ->
  NativeActionShape Nat Bool Bool String ProgramValue (fst fixtureDictionaries) (snd fixtureDictionaries)
    (OInsert 5 Root (programLeaf Nothing)) (shapeTarget (observerPhysicalFinish ran False)) OInsertTag
    (MkRuntimeSnapshot (worldState (shapeTarget (observerPhysicalFinish ran False)))
      (Bind 5 (freshFiber (programLeaf Nothing) Root) :: bindings (registry (shapeTarget (observerPhysicalFinish ran False)))))
observerLateShape ran = case observerLateRaw ran of
  (source ** (target ** (sourceSnap, raw, targetSnap))) =>
    case transportApplyActionAcrossRuntimeSnapshot (fst fixtureDictionaries) (snd fixtureDictionaries)
      (OInsert 5 Root (programLeaf Nothing)) source finished (trans sourceSnap (sym (shapeSnapshot (observerPhysicalFinish ran False))))
      OInsertTag target raw of
      MkActionRuntimeTransport reached realRaw same => MkNativeActionShape reached
        (checkedFromRaw (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 5 Root (programLeaf Nothing)) finished reached OInsertTag
          (checkedActionTargetValid (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 2)
            (shapeTarget (observerBeginShape False)) finished LFinishTag (shapeChecked (observerPhysicalFinish ran False))) realRaw)
        (trans (sym same) (trans targetSnap (cong prepend
          (trans sourceSnap (sym (shapeSnapshot (observerPhysicalFinish ran False)))))))
  where
    0 finished : SystemState Nat Bool ProgramValue Bool String
    finished = shapeTarget (observerPhysicalFinish ran False)

    prepend : RuntimeSnapshot Nat Bool Bool String ProgramValue -> RuntimeSnapshot Nat Bool Bool String ProgramValue
    prepend snap = MkRuntimeSnapshot (snapshotWorld snap) (Bind 5 (freshFiber (programLeaf Nothing) Root) :: snapshotBindings snap)
