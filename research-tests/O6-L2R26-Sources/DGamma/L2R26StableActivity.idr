module DGamma.L2R26StableActivity

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R23CandidateWord
import DGamma.L2R25StableSchedule
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Transport the actual owner lifetime binding along the ORIGINAL stable
||| source. Every name excluded here comes from the source alphabet or the
||| checked birth's own foreignness proof; no target activity is supplied.
export
0 stableOriginalOwnerLookup : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} -> {eligible : name -> Type} -> {n : Nat} ->
  {initial, boundary, first, last : SystemState name key value world error} -> {history : Transitions initial boundary} ->
  {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history} ->
  {rest : Transitions first last} ->
  (run : StableSchedule ne ke owner eligible base n rest) ->
  (0 foreignDelay : (child : name) -> eligible child -> Not (owner = child)) ->
  (fiber : Fiber name key value world error) -> (0 found : lookupFiber @{ne} owner (registry first) = Just fiber) ->
  lookupFiber @{ne} owner (registry last) = Just fiber
stableOriginalOwnerLookup (StableEnd state) foreignDelay fiber found = found
stableOriginalOwnerLookup {ne} {owner} (StableWait edge later) foreignDelay fiber found =
  stableOriginalOwnerLookup later foreignDelay fiber (followForeignLabel ne owner fiber (delayEdge edge)
    (ORetire (childName edge)) Refl (foreignDelay (childName edge) (childEligible edge)) found)
stableOriginalOwnerLookup {ne} {ke} {owner} {first} (StableBirth {mid} root comp checked noRelease foreign separate later) foreignDelay fiber found =
  stableOriginalOwnerLookup later foreignDelay fiber (followForeignLabel ne owner fiber
    (Fired {before = first} {afterState = mid} ne ke (OInsert root Root comp) OInsertTag checked)
    (OInsert root Root comp) Refl foreign found)

||| Translate the preserved concrete fiber's actual lifecycle, not its
||| support flag, into the CP3 active-end observer.
export
0 activityFromObservedBinding : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (owner : name) -> (state : SystemState name key value world error) ->
  (fiber : Fiber name key value world error) ->
  (0 found : lookupFiber @{ne} owner (registry state) = Just fiber) ->
  (0 active : isActive (fiberLifecycle fiber) = True) -> supportedActiveAt @{ne} owner state = True
activityFromObservedBinding ne owner state fiber found active = rewrite found in active
