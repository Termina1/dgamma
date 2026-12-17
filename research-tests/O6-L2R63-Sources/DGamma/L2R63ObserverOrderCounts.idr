module DGamma.L2R63ObserverOrderCounts

import Data.List
import Data.Nat
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R10OrdinalData
import DGamma.L2R14ActionShapes
import DGamma.L2R21DependentProgram
import DGamma.L2R23ChainWord
import DGamma.L2R24SingletonFinish
import DGamma.L2R20DependentFixture
import DGamma.L2R62LifeColumnDebt
import DGamma.L2R62LifeOrderDebt
import DGamma.L2R62NativeLifecycleOwners
import DGamma.L2R63ReadyRootPriority
import DGamma.L2R63NoRegistrationObserver
import DGamma.L2R63SingletonOpened
import DGamma.L2R63ObserverCut
import DGamma.L2R63ObserverBirth
import DGamma.L2R63ObserverInsert
import DGamma.L2R63ObserverBeginShape
import DGamma.L2R63ObserverEffectRun
import DGamma.L2R63ObserverR24Finish
import DGamma.L2R63ObserverPhysicalFinish
import DGamma.L2R63ObserverLateShape
import DGamma.L2R63ObserverTapes
import DGamma.L2R63ObserverMiddleTape

%default total
%unbound_implicits off

||| All three full physical tapes have the same lifecycle word. The
||| independent root-priority debt, on the full action words, is 2/1/0.
export
0 observerOrderCounts : (ran : ObserverEffectRun) ->
  (nativeLifecycleOwners (fst (observerTapes ran)) = [2,2],
   nativeLifecycleOwners (observerMiddleTape ran) = [2,2],
   nativeLifecycleOwners (snd (observerTapes ran)) = [2,2],
   lifeOrderDebt readyRootPriority (chainWord (fst (observerTapes ran))) = 2,
   lifeOrderDebt readyRootPriority (chainWord (observerMiddleTape ran)) = 1,
   lifeOrderDebt readyRootPriority (chainWord (snd (observerTapes ran))) = 0)
observerOrderCounts ran = (Refl, Refl, Refl, Refl, Refl, Refl)
