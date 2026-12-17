module DGamma.L2R63ObserverR24Finish

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R20DependentFixture
import DGamma.L2R21DependentProgram
import DGamma.L2R24SingletonFinish
import DGamma.L2R63NoRegistrationObserver
import DGamma.L2R63SingletonOpened
import DGamma.L2R63ObserverCut
import DGamma.L2R63ObserverInsert
import DGamma.L2R63ObserverEffectRun

%default total
%unbound_implicits off

||| Use the existing R24 view/capability frame across the actual checked
||| OInsert5 on the open host. One witnessed callback feeds both Finish
||| rules, with no imported view equality or undo equality.
export
0 observerR24Finish : (ran : ObserverEffectRun) ->
  SingletonFinishPair Nat Bool Bool String ProgramValue (fst fixtureDictionaries) (snd fixtureDictionaries) 2
    (localWorld (resultLocal ran))
    (finishPayloadAfterEffect (snd fixtureDictionaries)
      (singletonOpened noRegistrationObserver Root (ProviderView 0 EmptyView)) id (ProviderView 0 EmptyView)
      (resultLocal ran) (resultUndo ran))
    (observerCut True False) (observerCut True True)
observerR24Finish ran = effectfulFinishAcrossInsert (fst fixtureDictionaries) (snd fixtureDictionaries) 2 5
  Root (programLeaf Nothing) (observerCut True False) (observerCut True True)
  (singletonOpened noRegistrationObserver Root (ProviderView 0 EmptyView)) (head (componentProgram noRegistrationObserver))
  id (ProviderView 0 EmptyView) (actualCaps ran) (resultLocal ran) (resultUndo ran)
  apart Refl (observerInsert True) Refl Refl Refl Refl (capsObserved ran) (callbackObserved ran)
  where
    0 apart : Not (the Nat 2 = 5)
    apart Refl impossible
