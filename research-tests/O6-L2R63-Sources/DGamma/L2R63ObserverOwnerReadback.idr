module DGamma.L2R63ObserverOwnerReadback

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP4DeletionSelectedForeignLifecycleAnchorTrace
import DGamma.CP4RuntimeBindings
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
import DGamma.L2R63ObserverPhysicalFinish
import DGamma.L2R63ReadReplacementShape

%default total
%unbound_implicits off

||| A03/A04 readbacks on both actual legs: installed opening and finished
||| owner payloads, and the unchanged component declaration at Finish.
export
0 observerOwnerReadback : (ran : ObserverEffectRun) -> (early : Bool) ->
  (lookupFiber @{fst fixtureDictionaries} 2 (registry (shapeTarget (observerBeginShape early))) =
     Just (singletonOpened noRegistrationObserver Root (ProviderView 0 EmptyView)),
   lookupFiber @{fst fixtureDictionaries} 2 (registry (shapeTarget (observerPhysicalFinish ran early))) =
     Just (finishPayloadAfterEffect (snd fixtureDictionaries)
       (singletonOpened noRegistrationObserver Root (ProviderView 0 EmptyView)) id (ProviderView 0 EmptyView)
       (resultLocal ran) (resultUndo ran)),
   fiberComponent (finishPayloadAfterEffect (snd fixtureDictionaries)
     (singletonOpened noRegistrationObserver {name = Nat} Root (ProviderView 0 EmptyView)) id (ProviderView 0 EmptyView)
     (resultLocal ran) (resultUndo ran)) = noRegistrationObserver)
observerOwnerReadback ran early = (readBegin, readFinish, trans
  (checkedStepPreservesPresentComponent (fst fixtureDictionaries) (snd fixtureDictionaries) 2 (LAdvance 2) LFinishTag
    (shapeTarget (observerBeginShape early)) (shapeTarget (observerPhysicalFinish ran early))
    (shapeChecked (observerPhysicalFinish ran early)) opened done readBegin readFinish)
  (checkedStepPreservesPresentComponent (fst fixtureDictionaries) (snd fixtureDictionaries) 2 (LBegin 2) LBeginTag
    (observerCut False early) (shapeTarget (observerBeginShape early)) (shapeChecked (observerBeginShape early))
    (freshFiber noRegistrationObserver Root) opened (initial early) readBegin))
  where
    opened, done : Fiber Nat Bool ProgramValue Bool String
    opened = singletonOpened noRegistrationObserver Root (ProviderView 0 EmptyView)
    done = finishPayloadAfterEffect (snd fixtureDictionaries) opened id (ProviderView 0 EmptyView) (resultLocal ran) (resultUndo ran)

    0 initial : (side : Bool) -> lookupFiber @{fst fixtureDictionaries} 2 (registry (observerCut False side)) =
      Just (freshFiber noRegistrationObserver Root)
    initial False = Refl
    initial True = Refl

    0 framed : (side : Bool) -> lookupFiber @{fst fixtureDictionaries} 2 (registry (observerCut True side)) = Just opened
    framed False = Refl
    framed True = Refl

    0 readBegin : lookupFiber @{fst fixtureDictionaries} 2 (registry (shapeTarget (observerBeginShape early))) = Just opened
    readBegin = readReplacementShape 2 (registry (observerCut False early)) (freshFiber noRegistrationObserver Root)
      opened (initial early) (observerBeginShape early)

    0 readFinish : lookupFiber @{fst fixtureDictionaries} 2 (registry (shapeTarget (observerPhysicalFinish ran early))) = Just done
    readFinish = readReplacementShape 2 (registry (observerCut True early)) opened done (framed early) (observerPhysicalFinish ran early)
