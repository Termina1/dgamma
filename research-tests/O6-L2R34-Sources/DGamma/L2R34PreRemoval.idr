module DGamma.L2R34PreRemoval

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

||| At the actual pre-removal cut the finished actor is active and all
||| three attached fibers are present; only the first two are retired.
export
0 preRemovalSiblings :
  (supportedActiveAt @{fst fixtureDictionaries} 0 (siblingState 10) = True,
   lookupFiber @{fst fixtureDictionaries} 1 (registry (siblingState 10)) =
     Just (retireFiber (freshFiber (anchorComponent True) (ChildOf 0))),
   lookupFiber @{fst fixtureDictionaries} 2 (registry (siblingState 10)) =
     Just (retireFiber (freshFiber (anchorComponent False) (ChildOf 0))),
   lookupFiber @{fst fixtureDictionaries} 3 (registry (siblingState 10)) =
     Just (freshFiber (siblingProgram []) (ChildOf 0)))
preRemovalSiblings = (Refl, Refl, Refl, Refl)
