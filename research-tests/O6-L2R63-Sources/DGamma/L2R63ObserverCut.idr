module DGamma.L2R63ObserverCut

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.L2R10OrdinalData
import DGamma.L2R20DependentFixture
import DGamma.L2R21DependentProgram
import DGamma.L2R63NoRegistrationObserver
import DGamma.L2R63SingletonOpened

%default total
%unbound_implicits off

||| Seeded active R21 provider0; the new singleton host is Root2, with no
||| child allocation. Root5 is fresh and neutral. Fixture construction is
||| separate from the checked actions that authenticate these cuts.
public export
observerCut : (opened, withForeign : Bool) -> SystemState Nat Bool ProgramValue Bool String
observerCut opened withForeign = addForeign withForeign opened
  where
    freshHost : SystemState Nat Bool ProgramValue Bool String
    freshHost = MkSystemState False (insertBinding @{fst fixtureDictionaries} 2
      (freshFiber noRegistrationObserver Root) (registry (programState False 0)) Refl)
    localCut : Bool -> SystemState Nat Bool ProgramValue Bool String
    localCut False = freshHost
    localCut True = MkSystemState False (replaceBinding @{fst fixtureDictionaries} 2
      (singletonOpened noRegistrationObserver Root (ProviderView 0 EmptyView)) (registry freshHost))
    addForeign : Bool -> Bool -> SystemState Nat Bool ProgramValue Bool String
    addForeign False didBegin = localCut didBegin
    addForeign True didBegin = MkSystemState False (insertBinding @{fst fixtureDictionaries}
      5 (freshFiber (programLeaf Nothing) Root) (registry (localCut didBegin)) (stillAbsent didBegin))
      where
        0 stillAbsent : (beginSeen : Bool) -> lookupFiber {key = Bool} {value = ProgramValue} {world = Bool} {error = String}
          @{fst fixtureDictionaries} 5 (registry (localCut beginSeen)) = Nothing
        stillAbsent False = Refl
        stillAbsent True = Refl
