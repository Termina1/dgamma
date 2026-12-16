module DGamma.L2R63ObserverLateRaw

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP4RuntimeBindings
import DGamma.L2R10OrdinalData
import DGamma.L2R13InsertExtensional
import DGamma.L2R15OperationSnapshots
import DGamma.L2R20DependentFixture
import DGamma.L2R21DependentProgram
import DGamma.L2R24SingletonFinish
import DGamma.L2R63NoRegistrationObserver
import DGamma.L2R63SingletonOpened
import DGamma.L2R63ObserverCut
import DGamma.L2R63ObserverEffectRun

%default total
%unbound_implicits off

||| Native raw Root5 insertion on the canonical table frame of the old
||| R24 Finish. The actual late leg will transport this result to its own
||| reached state, not identify the two registry certificates.
export
0 observerLateRaw : (ran : ObserverEffectRun) ->
  (source : SystemState Nat Bool ProgramValue Bool String **
    (target : SystemState Nat Bool ProgramValue Bool String **
      (runtimeSnapshot source = MkRuntimeSnapshot (localWorld (resultLocal ran))
        (replaceEntries @{fst fixtureDictionaries} 2 (finishPayloadAfterEffect (snd fixtureDictionaries)
          (singletonOpened noRegistrationObserver Root (ProviderView 0 EmptyView)) id (ProviderView 0 EmptyView)
          (resultLocal ran) (resultUndo ran)) (bindings (registry (observerCut True False)))),
       applyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (OInsert 5 Root (programLeaf Nothing)) source = Just (OInsertTag, target),
       runtimeSnapshot target = MkRuntimeSnapshot (worldState source)
         (Bind 5 (freshFiber (programLeaf Nothing) Root) :: bindings (registry source)))))
observerLateRaw ran = (source ** (target **
  (nativeReplaceSnapshot (fst fixtureDictionaries) 2 done (localWorld (resultLocal ran)) (registry (observerCut True False)),
   Refl, freshInsertSnapshot (fst fixtureDictionaries) 5 (freshFiber (programLeaf Nothing) Root)
      (worldState source) (registry source) absent)))
  where
    done : Fiber Nat Bool ProgramValue Bool String
    done = finishPayloadAfterEffect (snd fixtureDictionaries) (singletonOpened noRegistrationObserver Root (ProviderView 0 EmptyView))
      id (ProviderView 0 EmptyView) (resultLocal ran) (resultUndo ran)
    source : SystemState Nat Bool ProgramValue Bool String
    source = MkSystemState (localWorld (resultLocal ran)) (replaceBinding @{fst fixtureDictionaries} 2 done (registry (observerCut True False)))
    0 absent : lookupFiber {key = Bool} {value = ProgramValue} {world = Bool} {error = String} @{fst fixtureDictionaries} 5 (registry source) = Nothing
    absent = Refl
    target : SystemState Nat Bool ProgramValue Bool String
    target = MkSystemState (worldState source) (insertBinding @{fst fixtureDictionaries} 5
      (freshFiber (programLeaf Nothing) Root) (registry source) absent)
