module DGamma.L2R35ChildPlacement

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R34Birth
import DGamma.L2R35NeutralLocation
import DGamma.L2R35NeutralOrdinals
import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| This is the located/freshness/before-every-own-life body of the
||| frozen child field for Child3/parent0. No earlier-root field assumed.
export
0 neutralChildPlacementBody : {0 end : SystemState Nat Bool (\key => Unit) Unit String} ->
  (suffix : Transitions (siblingState 10) end) ->
  (component : Component Bool (\key => Unit) Unit String **
   birth : LocatedGeneratedRegistration 3 0 component (appendTransitions siblingPrefix suffix) **
   (lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
      @{fst fixtureDictionaries} 3 (registry (registrationBefore birth)) = Nothing,
    (action : Action Nat Bool (\key => Unit) Unit String) ->
    (life : LocatedActionOccurrence action (appendTransitions siblingPrefix suffix)) ->
    isLifecycleAction action = True -> actionOwner action = 3 ->
    LT (registrationOrdinal birth) (locatedActionOrdinal life)))
neutralChildPlacementBody suffix = case sharedNeutralBirth suffix of
  (birth ** (slot, fresh)) => (siblingProgram [] ** birth ** (fresh, \action, life, isLife, own =>
    replace {p = \earlier => LT earlier (locatedActionOrdinal life)} (sym slot)
      (neutralLifeAfterBirthOrdinal suffix life isLife own)))
