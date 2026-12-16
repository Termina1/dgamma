module DGamma.L2R34Birth

import Builtin
import Prelude.Types
import Prelude.Basics
import Prelude.Interfaces
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R27Program
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Native Child3 birth location, not merely a requested tag or a catalog
||| entry. The allocation transitions from actual absence to this attached
||| neutral child, and has physical ordinal 6 in the same empty-origin run.
export
0 siblingThirdBirth :
  (location : LocatedGeneratedRegistration 3 0 (siblingProgram []) siblingPrefix **
    (registrationOrdinal location = 6,
     lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit} @{fst fixtureDictionaries} 3 (registry (registrationBefore location)) = Nothing,
     lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit} @{fst fixtureDictionaries} 3 (registry (registrationAfter location)) =
       Just (freshFiber (siblingProgram []) (ChildOf 0))))
siblingThirdBirth = (MkLocatedGeneratedRegistration (siblingState 6) (siblingState 7)
  past (siblingEdge 6) future Refl Refl ** (Refl, Refl, Refl))
  where
    0 past : Transitions (siblingState 0) (siblingState 6)
    past = MoreTransitions (siblingEdge 0) (MoreTransitions (siblingEdge 1)
      (MoreTransitions (siblingEdge 2) (MoreTransitions (siblingEdge 3)
        (MoreTransitions (siblingEdge 4) (MoreTransitions (siblingEdge 5) NoTransitions)))))
    0 future : Transitions (siblingState 7) (siblingState 10)
    future = MoreTransitions (siblingEdge 7)
      (MoreTransitions (siblingEdge 8) (MoreTransitions (siblingEdge 9) NoTransitions))
