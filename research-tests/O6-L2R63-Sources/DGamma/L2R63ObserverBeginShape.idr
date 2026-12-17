module DGamma.L2R63ObserverBeginShape

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP4RuntimeBindings
import DGamma.L2R10OrdinalData
import DGamma.L2R14ActionShapes
import DGamma.L2R15OperationSnapshots
import DGamma.L2R20DependentFixture
import DGamma.L2R21DependentProgram
import DGamma.L2R63NoRegistrationObserver
import DGamma.L2R63SingletonOpened
import DGamma.L2R63ObserverCut

%default total
%unbound_implicits off

||| Produce each real Begin on its own ordered input registry. On the
||| early leg we retain its own replacement and uniqueness evidence;
||| we do not identify it with insertion onto an already-open registry.
public export
0 observerBeginShape : (early : Bool) -> NativeActionShape Nat Bool Bool String ProgramValue
  (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 2) (observerCut False early) LBeginTag
  (MkRuntimeSnapshot False (replaceEntries @{fst fixtureDictionaries} 2
    (singletonOpened noRegistrationObserver Root (ProviderView 0 EmptyView)) (bindings (registry (observerCut False early)))))
observerBeginShape early = MkNativeActionShape
  (MkSystemState False (replaceBinding @{fst fixtureDictionaries} 2 payload (registry (observerCut False early))))
  (observed early) (nativeReplaceSnapshot (fst fixtureDictionaries) 2 payload False (registry (observerCut False early)))
  where
    payload : Fiber Nat Bool ProgramValue Bool String
    payload = singletonOpened noRegistrationObserver Root (ProviderView 0 EmptyView)

    0 observed : (side : Bool) -> checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
      (LBegin 2) (observerCut False side) = Just (LBeginTag,
        MkSystemState False (replaceBinding @{fst fixtureDictionaries} 2 payload (registry (observerCut False side))))
    observed False = Refl
    observed True = Refl
