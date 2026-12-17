module DGamma.L2R63ObserverBirth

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
import DGamma.L2R63ObserverCut

%default total
%unbound_implicits off

||| Genuine owner birth from the active provider input; provider0 is
||| seeded, so this is not yet a trace from the empty registry.
export
0 observerBirth : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
  (OInsert 2 Root noRegistrationObserver) (programState False 0) = Just (OInsertTag, observerCut False False)
observerBirth = Refl
