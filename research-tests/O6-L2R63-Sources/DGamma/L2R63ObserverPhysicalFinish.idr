module DGamma.L2R63ObserverPhysicalFinish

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
import DGamma.L2R20DependentFixture
import DGamma.L2R21DependentProgram
import DGamma.L2R24SingletonFinish
import DGamma.L2R63NoRegistrationObserver
import DGamma.L2R63SingletonOpened
import DGamma.L2R63ObserverCut
import DGamma.L2R63ObserverBeginShape
import DGamma.L2R63ObserverEffectRun
import DGamma.L2R63ObserverR24Finish
import DGamma.L2R63ObserverOpenSnapshots

%default total
%unbound_implicits off

||| Produce Finish at the exact physical successor of each actual Begin.
||| Runtime-data transport supplies the evaluator result on that state;
||| it does not equate independently built coeffect proof objects.
export
0 observerPhysicalFinish : (ran : ObserverEffectRun) -> (early : Bool) ->
  NativeActionShape Nat Bool Bool String ProgramValue (fst fixtureDictionaries) (snd fixtureDictionaries)
    (LAdvance 2) (shapeTarget (observerBeginShape early)) LFinishTag
    (MkRuntimeSnapshot (localWorld (resultLocal ran)) (replaceEntries @{fst fixtureDictionaries} 2
      (finishPayloadAfterEffect (snd fixtureDictionaries) (singletonOpened noRegistrationObserver Root (ProviderView 0 EmptyView))
        id (ProviderView 0 EmptyView) (resultLocal ran) (resultUndo ran)) (bindings (registry (observerCut True early)))))
observerPhysicalFinish ran early = transport (select early)
  where
    payload : Fiber Nat Bool ProgramValue Bool String
    payload = finishPayloadAfterEffect (snd fixtureDictionaries) (singletonOpened noRegistrationObserver Root (ProviderView 0 EmptyView))
      id (ProviderView 0 EmptyView) (resultLocal ran) (resultUndo ran)

    0 select : (side : Bool) ->
      NativeActionShape Nat Bool Bool String ProgramValue (fst fixtureDictionaries) (snd fixtureDictionaries)
        (LAdvance 2) (observerCut True side) LFinishTag
        (MkRuntimeSnapshot (localWorld (resultLocal ran)) (replaceEntries @{fst fixtureDictionaries} 2 payload (bindings (registry (observerCut True side)))))
    select False = finishBeforeInsert (observerR24Finish ran)
    select True = finishAfterInsert (observerR24Finish ran)

    0 transport : (finish : NativeActionShape Nat Bool Bool String ProgramValue (fst fixtureDictionaries) (snd fixtureDictionaries)
      (LAdvance 2) (observerCut True early) LFinishTag
      (MkRuntimeSnapshot (localWorld (resultLocal ran)) (replaceEntries @{fst fixtureDictionaries} 2 payload (bindings (registry (observerCut True early)))))) ->
      NativeActionShape Nat Bool Bool String ProgramValue (fst fixtureDictionaries) (snd fixtureDictionaries)
        (LAdvance 2) (shapeTarget (observerBeginShape early)) LFinishTag
        (MkRuntimeSnapshot (localWorld (resultLocal ran)) (replaceEntries @{fst fixtureDictionaries} 2 payload (bindings (registry (observerCut True early)))))
    transport finish = case transportApplyActionAcrossRuntimeSnapshot (fst fixtureDictionaries) (snd fixtureDictionaries)
      (LAdvance 2) (observerCut True early) (shapeTarget (observerBeginShape early)) (sym (observerOpenSnapshots early))
      LFinishTag (shapeTarget finish) (checkedActionProjects (fst fixtureDictionaries) (snd fixtureDictionaries)
        (LAdvance 2) (observerCut True early) (shapeTarget finish) LFinishTag (shapeChecked finish)) of
      MkActionRuntimeTransport reached raw same => MkNativeActionShape reached
        (checkedFromRaw (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 2) (shapeTarget (observerBeginShape early)) reached LFinishTag
          (checkedActionTargetValid (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 2) (observerCut False early)
            (shapeTarget (observerBeginShape early)) LBeginTag (shapeChecked (observerBeginShape early))) raw)
        (trans (sym same) (shapeSnapshot finish))
