module DGamma.L2R63ObserverLateRootRead

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP4RuntimeBindings
import DGamma.L2R10OrdinalData
import DGamma.L2R14ActionShapes
import DGamma.L2R20DependentFixture
import DGamma.L2R21DependentProgram
import DGamma.L2R24SingletonFinish
import DGamma.L2R63NoRegistrationObserver
import DGamma.L2R63SingletonOpened
import DGamma.L2R63ObserverCut
import DGamma.L2R63ObserverEffectRun
import DGamma.L2R63ObserverBeginShape
import DGamma.L2R63ObserverPhysicalFinish
import DGamma.L2R63ObserverLateShape

%default total
%unbound_implicits off

||| Read Root5 at the actual late insertion target, from the checked
||| fresh-head shape rather than an assumed endpoint or registry identity.
export
0 observerLateRootRead : (ran : ObserverEffectRun) ->
  lookupFiber {key = Bool} {world = Bool} {error = String} {value = ProgramValue} @{fst fixtureDictionaries}
    5 (registry (shapeTarget (observerLateShape ran))) = Just (freshFiber (programLeaf Nothing) Root)
observerLateRootRead ran = trans (byEntries (registry (shapeTarget (observerLateShape ran))))
  (trans (cong (lookupEntries @{fst fixtureDictionaries} 5) (cong snapshotBindings (shapeSnapshot (observerLateShape ran)))) Refl)
  where
    0 byEntries : (cells : Registry Nat Bool ProgramValue Bool String) ->
      lookupFiber @{fst fixtureDictionaries} 5 cells = lookupEntries @{fst fixtureDictionaries} 5 (bindings cells)
    byEntries (MkCoeffectContext entries _) = Refl
