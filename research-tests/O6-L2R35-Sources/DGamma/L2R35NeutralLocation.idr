module DGamma.L2R35NeutralLocation

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R34Birth
import DGamma.L2R35SurvivingBirth
import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Real Child3 registration@6 stays the same event across any appended
||| native tail at the shared cut. Absence is at the same old source cut.
export
0 sharedNeutralBirth : {0 end : SystemState Nat Bool (\key => Unit) Unit String} ->
  (suffix : Transitions (siblingState 10) end) ->
  (birth : LocatedGeneratedRegistration 3 0 (siblingProgram []) (appendTransitions siblingPrefix suffix) **
    (registrationOrdinal birth = 6,
     lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
       @{fst fixtureDictionaries} 3 (registry (registrationBefore birth)) = Nothing))
sharedNeutralBirth suffix = case siblingThirdBirth of
  (birth ** (slot, fresh, born)) => case carryGeneratedRegistration suffix birth of
    (extended ** (sameSlot, sameCut)) => (extended ** (trans sameSlot slot,
      replace {p = \state => lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
        @{fst fixtureDictionaries} 3 (registry state) = Nothing} (sym sameCut) fresh))
