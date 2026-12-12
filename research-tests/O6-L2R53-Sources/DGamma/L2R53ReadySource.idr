module DGamma.L2R53ReadySource

import Data.Fin
import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.L2R10OrdinalData
import DGamma.L2R34Native
import DGamma.L2R34Release
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R41ReleasePhase
import DGamma.L2R39ParentStem
import DGamma.L2R44CanonicalRun
import DGamma.L2R45Source
import DGamma.L2R53Publisher
import DGamma.L2R53ReplaceRootSuffix

%default total
%unbound_implicits off

||| The concrete states of the NEW root payloads, beginning after both
||| original removals. The checked births are established separately.
public export
publishingRootCut : Fin 3 -> SystemState Nat Bool (\_ => Unit) Unit String
publishingRootCut index = cut index
  where
  released : SystemState Nat Bool (\_ => Unit) Unit String
  released = MkSystemState () (releasedRegistry (fst fixtureDictionaries)
    (registry (siblingState 10)) [1,2])
  rootFour, rootFive : SystemState Nat Bool (\_ => Unit) Unit String
  rootFour = MkSystemState () (insertBinding @{fst fixtureDictionaries} 4
    (freshFiber (publishingRoot True) Root) (registry released) Refl)
  rootFive = MkSystemState () (insertBinding @{fst fixtureDictionaries} 5
    (freshFiber (publishingRoot False) Root) (registry rootFour) Refl)
  cut : Fin 3 -> SystemState Nat Bool (\_ => Unit) Unit String
  cut 0 = released
  cut 1 = rootFour
  cut 2 = rootFive
