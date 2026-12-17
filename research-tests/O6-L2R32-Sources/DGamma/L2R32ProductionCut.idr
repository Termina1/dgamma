module DGamma.L2R32ProductionCut

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Data.Nat
import Decidable.Equality

import Data.Bool

%default total
%unbound_implicits off

||| Build the production (not the namesake research) tape from a native prefix.
public export
0 productionTape : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, final : SystemState name key value world error} ->
  (run : Transitions first final) -> DGamma.CP3.AvailabilityTrace name key world error value run
productionTape {first} NoTransitions = DGamma.CP3.AvailabilityEnd first
productionTape {first} (MoreTransitions step rest) = DGamma.CP3.AvailabilityStep first step rest (productionTape rest)

||| The current cut checks the endpoint of the actual before tape.
export
0 productionCutAtEnd : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (comp : Component key value world error) ->
  {first, final : SystemState name key value world error} -> (run : Transitions first final) ->
  DGamma.CP3.rootCutCompatible name key world error value ne ke comp
    (transitionCount run) (productionTape run) =
  DGamma.CP3.rootDeclaredProvisionsFree name key world error value ke comp final
productionCutAtEnd ne ke comp NoTransitions = Refl
productionCutAtEnd ne ke comp (MoreTransitions step rest) = productionCutAtEnd ne ke comp rest

||| A false check on the whole suffix blocks every cut at or before that
||| suffix starts. In particular there is no need to test snapshots earlier
||| than the immediate barrier one by one.
export
0 productionCutInheritsFailure : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (comp : Component key value world error) ->
  {first, middle, final : SystemState name key value world error} ->
  (pre : Transitions first middle) -> (tail : Transitions middle final) ->
  (0 failure : DGamma.CP3.rootCutCompatible name key world error value ne ke comp 0 (productionTape tail) = False) ->
  (earlier : Nat) -> (0 bounded : LTE earlier (transitionCount pre)) ->
  DGamma.CP3.rootCutCompatible name key world error value ne ke comp earlier
    (productionTape (appendTransitions pre tail)) = False
productionCutInheritsFailure ne ke comp NoTransitions tail failure Z bounded = failure
productionCutInheritsFailure ne ke comp NoTransitions tail failure (S k) bounded = absurd bounded
productionCutInheritsFailure {name} {key} {world} {error} {value} {first} ne ke comp
  (MoreTransitions (Fired sourceNe sourceKe action tag checked) rest) tail failure Z bounded =
  rewrite productionCutInheritsFailure ne ke comp rest tail failure 0 LTEZero in
    rewrite andFalseFalse (not (DGamma.CP3.rootInputAtSource name key world error value ne action first)) in

    andFalseFalse (DGamma.CP3.rootDeclaredProvisionsFree name key world error value ke comp first)
productionCutInheritsFailure ne ke comp (MoreTransitions step rest) tail failure (S k) (LTESucc bounded) =
  productionCutInheritsFailure ne ke comp rest tail failure k bounded

||| Evidence about the immediate predecessor, not the current snapshot.
||| The append index fixes the predecessor's before state and exact edge.
public export
data ProductionBirthBarrier : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (comp : Component key value world error) ->
  {first, current : SystemState name key value world error} -> Transitions first current -> Type where
  AtProductionOrigin : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {comp : Component key value world error} ->
    {first : SystemState name key value world error} ->
    ProductionBirthBarrier ne ke comp (NoTransitions {state = first})
  AfterProductionBarrier : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {comp : Component key value world error} ->
    {first, before, current : SystemState name key value world error} ->
    (pre : Transitions first before) -> (edge : Transition before current) ->
    (0 reason : Either
      (DGamma.CP3.rootDeclaredProvisionsFree name key world error value ke comp before = False)
      (DGamma.CP3.rootInputAtSource name key world error value ne (transitionAction edge) before = True)) ->
    ProductionBirthBarrier ne ke comp (appendTransitions pre (MoreTransitions edge NoTransitions))

||| The last edge rejects a cut even when its destination is free.
export
0 immediateBarrierRejects : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (comp : Component key value world error) ->
  {before, current : SystemState name key value world error} -> (edge : Transition before current) ->
  (0 reason : Either
    (DGamma.CP3.rootDeclaredProvisionsFree name key world error value ke comp before = False)
    (DGamma.CP3.rootInputAtSource name key world error value ne (transitionAction edge) before = True)) ->
  DGamma.CP3.rootCutCompatible name key world error value ne ke comp 0 (productionTape (MoreTransitions edge NoTransitions)) = False
immediateBarrierRejects ne ke comp (Fired sourceNe sourceKe action tag checked) (Left blocked) = rewrite blocked in Refl
immediateBarrierRejects {name} {key} {world} {error} {value} ne ke comp {before}
  (Fired sourceNe sourceKe action tag checked) (Right input) =
  rewrite input in andFalseFalse (DGamma.CP3.rootDeclaredProvisionsFree name key world error value ke comp before)

||| Failure at the physically last edge excludes all strictly earlier cuts.
export
0 productionBarrierExcludesEarlier : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (comp : Component key value world error) ->
  {first, current : SystemState name key value world error} -> {pre : Transitions first current} ->
  (0 barrier : ProductionBirthBarrier ne ke comp pre) -> (earlier : Nat) ->
  (0 bounded : LT earlier (transitionCount pre)) ->
  DGamma.CP3.rootCutCompatible name key world error value ne ke comp earlier (productionTape pre) = False
productionBarrierExcludesEarlier ne ke comp AtProductionOrigin earlier bounded = absurd bounded
productionBarrierExcludesEarlier ne ke comp (AfterProductionBarrier beforeLast edge reason) earlier bounded =
  productionCutInheritsFailure ne ke comp beforeLast (MoreTransitions edge NoTransitions)
    (immediateBarrierRejects ne ke comp edge reason) earlier
    (fromLteSucc (replace {p = LTE (S earlier)} (transitionCountAppendOrdinary beforeLast (MoreTransitions edge NoTransitions)) bounded))
  where
    0 transitionCountAppendOrdinary : {start, join, end : SystemState name key value world error} ->
      (left : Transitions start join) -> (right : Transitions join end) ->
      transitionCount (appendTransitions left right) = transitionCount right + transitionCount left
    transitionCountAppendOrdinary NoTransitions right = sym (plusZeroRightNeutral (transitionCount right))
    transitionCountAppendOrdinary (MoreTransitions step rest) right =
      trans (cong S (transitionCountAppendOrdinary rest right)) (plusSuccRightSucc (transitionCount right) (transitionCount rest))

||| Assemble the frozen CP3 clause for this very located birth. The prefix
||| index includes the original before states, action and source transition.
export
0 earliestByImmediateBarrier : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {root : name} -> {comp : Component key value world error} ->
  {first, final : SystemState name key value world error} -> {run : Transitions first final} ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) run) ->
  (0 openHere : DGamma.CP3.rootDeclaredProvisionsFree name key world error value ke comp (actionBeforeState birth) = True) ->
  (0 barrier : ProductionBirthBarrier ne ke comp (beforeActionOccurrence birth)) ->
  DGamma.CP3.EarliestAvailableRootBirth name key world error value ne ke run root comp birth
earliestByImmediateBarrier ne ke {comp} birth openHere barrier =
  DGamma.CP3.MkEarliestAvailableRootBirth (productionTape (beforeActionOccurrence birth))
    (trans (productionCutAtEnd ne ke comp (beforeActionOccurrence birth)) openHere)
    (\ earlier, bounded => productionBarrierExcludesEarlier ne ke comp barrier earlier bounded)
