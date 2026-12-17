module DGamma.L2R63ObserverInsert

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
import DGamma.L2R63NoRegistrationObserver
import DGamma.L2R63SingletonOpened
import DGamma.L2R63ObserverCut

%default total
%unbound_implicits off

||| Both the early OInsert5 and the OInsert5 on the already opened
||| R24-style leg are actual checked native insertions.
public export
0 observerInsert : (opened : Bool) -> checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
  (OInsert 5 Root (programLeaf Nothing)) (observerCut opened False) = Just (OInsertTag, observerCut opened True)
observerInsert False = Refl
observerInsert True = Refl
