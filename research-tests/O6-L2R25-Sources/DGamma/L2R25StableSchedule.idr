module DGamma.L2R25StableSchedule

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R6ForcedScan
import DGamma.L2R20RetireSquare
import DGamma.L2R22ArbitraryGroup
import Prelude.EqOrd
import DGamma.L2R5RootCatalog
import DGamma.L2R20RetireSpine
import Data.Bool
import Data.List.Elem
import Data.Nat
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Fixed source-only delay class. The label is classified independently of
||| the root being selected; the child lookup and checked Retire are real.
public export
record StableDelay (name, key, world, error : Type) (value : key -> Type)
  (ne : DecEq name) (ke : DecEq key) (owner : name) (eligible : name -> Type)
  (source, target : SystemState name key value world error) where
  constructor MkStableDelay
  childName : name
  childBefore : Fiber name key value world error
  0 childEligible : eligible childName
  0 childLookup : lookupFiber @{ne} childName (registry source) = Just childBefore
  0 childOwned : fiberParent childBefore = ChildOf owner
  0 delayValid : registryWellFormed @{ne} @{ke} source = True
  0 delayChecked : checkedApplyAction @{ne} @{ke} (ORetire childName) source = Just (ORetireTag, target)

public export
0 delayEdge : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} -> {eligible : name -> Type} ->
  {source, end : SystemState name key value world error} ->
  StableDelay name key world error value ne ke owner eligible source end -> Transition source end
delayEdge {ne} {ke} delay = Fired ne ke (ORetire (childName delay)) ORetireTag (delayChecked delay)

||| Root eligibility is independent of every later replay. In particular a
||| propagated earlier Retire is still foreign when the next birth is chosen.
public export
0 selectStableDelay : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {root, owner : name} -> {eligible : name -> Type} ->
  {source, end : SystemState name key value world error} ->
  (0 foreign : Not (owner = root)) ->
  (0 separate : (child : name) -> eligible child -> Not (child = root)) ->
  StableDelay name key world error value ne ke owner eligible source end ->
  ForeignRetire name key world error value ne ke root owner source end
selectStableDelay foreign separate delay = MkForeignRetire (childName delay) (childBefore delay)
  (childLookup delay) (childOwned delay) foreign (separate (childName delay) (childEligible delay))
  (delayValid delay) (delayChecked delay)

||| The source grammar contains no target check, phase, or move oracle.
||| The birth index counts actual insertions; delays are individually native.
public export
data StableSchedule : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner : name) -> (eligible : name -> Type) ->
  {initial, boundary : SystemState name key value world error} -> {history : Transitions initial boundary} ->
  DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history -> Nat ->
  {first, last : SystemState name key value world error} -> Transitions first last -> Type where
  StableEnd : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} -> {eligible : name -> Type} ->
    {initial, boundary : SystemState name key value world error} -> {history : Transitions initial boundary} ->
    {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history} ->
    (state : SystemState name key value world error) -> StableSchedule ne ke owner eligible base 0 (NoTransitions {state})
  StableWait : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} -> {eligible : name -> Type} -> {n : Nat} ->
    {initial, boundary, first, mid, last : SystemState name key value world error} -> {history : Transitions initial boundary} ->
    {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history} -> {rest : Transitions mid last} ->
    (edge : StableDelay name key world error value ne ke owner eligible first mid) ->
    StableSchedule ne ke owner eligible base n rest ->
    StableSchedule ne ke owner eligible base n (MoreTransitions (delayEdge edge) rest)
  StableBirth : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} -> {eligible : name -> Type} -> {n : Nat} ->
    {initial, boundary, first, mid, last : SystemState name key value world error} -> {history : Transitions initial boundary} ->
    {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history} -> {rest : Transitions mid last} ->
    (root : name) -> (comp : Component key value world error) ->
    (0 checked : checkedApplyAction @{ne} @{ke} (OInsert root Root comp) first = Just (OInsertTag, mid)) ->
    (0 noRelease : (b : Nat) -> scanReleaseOrdinals ne ke comp 0 b base = []) ->
    (0 foreign : Not (owner = root)) -> (0 separate : (child : name) -> eligible child -> Not (child = root)) ->
    StableSchedule ne ke owner eligible base n rest ->
    StableSchedule ne ke owner eligible base (S n) (MoreTransitions (Fired {before = first} {afterState = mid} ne ke (OInsert root Root comp) OInsertTag checked) rest)

||| Produce both the exact trail and its scan capital at every cursor. A
||| delayed Retire has an actual source; it contributes one physical slot
||| and neither a root catalog entry nor a release ordinal.
export
0 observeStableSchedule : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} -> {eligible : name -> Type} -> {n : Nat} ->
  {initial, boundary, first, last : SystemState name key value world error} ->
  {history : Transitions initial boundary} -> {trace : Transitions first last} ->
  {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history} ->
  StableSchedule ne ke owner eligible base n trace -> ObservedGroupTail name key world error value ne ke base trace
observeStableSchedule (StableEnd state) = MkObservedGroupTail (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd state)
  (\_, _, _ => Refl) (\_, _, member => absurd member)
observeStableSchedule (StableWait {first} {rest} edge more) = case observeStableSchedule more of
  MkObservedGroupTail tail silent index => MkObservedGroupTail
    (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep first (delayEdge edge) rest tail)
    (\observing, offset, bound => rewrite andFalseFalse (offset < bound) in silent observing (S offset) bound)
    (\offset, entry, member => case index (S offset) entry member of
      (laterBound, absent) => (lteSuccLeft laterBound, absent))
observeStableSchedule {ne} {ke} {owner} {base} (StableBirth {first} root comp checked noRelease foreign separate more) =
  observeDelayedBirth {nameEq = ne} {keyEq = ke} {root} {owner} {base} comp (RetireEmpty first) checked noRelease
    (observeStableSchedule more)

||| Each Retire contributes once for each birth to its right. This is the
||| sum of cumulative earlier delays, calculated by the source structure.
public export
0 stableDelaySum : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} -> {eligible : name -> Type} -> {n : Nat} ->
  {initial, boundary, first, last : SystemState name key value world error} ->
  {history : Transitions initial boundary} -> {trace : Transitions first last} ->
  {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history} ->
  StableSchedule ne ke owner eligible base n trace -> Nat
stableDelaySum (StableEnd state) = 0
stableDelaySum (StableWait {n} edge more) = n + stableDelaySum more
stableDelaySum (StableBirth root comp checked noRelease foreign separate more) = stableDelaySum more

export
0 waitSum : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} -> {eligible : name -> Type} -> {n : Nat} ->
  {initial, boundary, first, mid, last : SystemState name key value world error} ->
  {history : Transitions initial boundary} -> {rest : Transitions mid last} ->
  {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history} ->
  (edge : StableDelay name key world error value ne ke owner eligible first mid) ->
  (tail : StableSchedule ne ke owner eligible base n rest) ->
  stableDelaySum (StableWait edge tail) = n + stableDelaySum tail
waitSum {n = Z} edge tail = Refl
waitSum {n = S earlier} edge tail = Refl

export
0 birthSum : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} -> {eligible : name -> Type} -> {n : Nat} ->
  {initial, boundary, first, mid, last : SystemState name key value world error} ->
  {history : Transitions initial boundary} -> {rest : Transitions mid last} ->
  {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history} ->
  (root : name) -> (comp : Component key value world error) ->
  (0 checked : checkedApplyAction @{ne} @{ke} (OInsert root Root comp) first = Just (OInsertTag, mid)) ->
  (0 noRelease : (b : Nat) -> scanReleaseOrdinals ne ke comp 0 b base = []) ->
  (0 foreign : Not (owner = root)) -> (0 separate : (child : name) -> eligible child -> Not (child = root)) ->
  (tail : StableSchedule ne ke owner eligible base n rest) ->
  stableDelaySum (StableBirth {first} {mid} root comp checked noRelease foreign separate tail) = stableDelaySum tail
birthSum root comp checked noRelease foreign separate tail = Refl
