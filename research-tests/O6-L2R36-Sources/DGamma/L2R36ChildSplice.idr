module DGamma.L2R36ChildSplice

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
import DGamma.L2R35ChildPlacement
import DGamma.L2R36SiblingCells
import DGamma.L2R36SupportGraph
import Data.DPair
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The complete dependent payload of the frozen child field, over a
||| physically indexed trace. Moving this type transports the birth as
||| well as every freshness and positional obligation of that birth.
public export
0 SurvivingChildTiming : {0 end : SystemState Nat Bool (\key => Unit) Unit String} ->
  Nat -> Nat -> Transitions (siblingState 0) end -> Type
SurvivingChildTiming child parent run =
  (component : Component Bool (\key => Unit) Unit String **
   birth : LocatedGeneratedRegistration child parent component run **
   (lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
      @{fst fixtureDictionaries} child (registry (registrationBefore birth)) = Nothing,
    (action : Action Nat Bool (\key => Unit) Unit String) ->
    (life : LocatedActionOccurrence action run) ->
    isLifecycleAction action = True -> actionOwner action = child ->
    LT (registrationOrdinal birth) (locatedActionOrdinal life)))

||| Reassociate the whole dependent child payload to the *actual* right
||| append used by the cursor. We do not recover an occurrence from a
||| matching word. Both the birth and all quantified positions move
||| through this one equality of native transition spines.
export
0 neutralTimingAtBoundary : {0 cut, end : SystemState Nat Bool (\key => Unit) Unit String} ->
  (middle : Transitions (siblingState 10) cut) -> (tail : Transitions cut end) ->
  SurvivingChildTiming 3 0 (appendTransitions (appendTransitions siblingPrefix middle) tail)
neutralTimingAtBoundary middle tail = replace {p = SurvivingChildTiming 3 0}
  (sym (appendTransitionsAssociative siblingPrefix middle tail))
  (neutralChildPlacementBody (appendTransitions middle tail))
