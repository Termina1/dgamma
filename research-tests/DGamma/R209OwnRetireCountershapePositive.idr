module DGamma.R209OwnRetireCountershapePositive

import DGamma.Core
import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.Section3Example
import DGamma.R193InstalledBlockResolverPositive
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Native Begin then Retire of actor 1 is legal: Retire does not require the
||| actor to be inactive. This is a local native word, not a sanctioned pair.
export
0 r209OwnBeginThenRetire :
  (middle : SystemState Nat ToyKey ToyValue ToyRuntime String **
    (afterState : SystemState Nat ToyKey ToyValue ToyRuntime String **
      (checkedApplyAction @{the (DecEq Nat) %search} @{the (DecEq ToyKey) %search} (LBegin 1) r193FrameBefore = Just (LBeginTag, middle),
       checkedApplyAction @{the (DecEq Nat) %search} @{the (DecEq ToyKey) %search} (ORetire 1) middle = Just (ORetireTag, afterState))))
r209OwnBeginThenRetire =
  (MkSystemState (MkToyRuntime True False)
      (replaceBinding @{the (DecEq Nat) %search} 1 (MkFiber emptyConsumerComponent Root False emptyOwned (Reloading [] id (ProviderView 0 EmptyView))) (registry r193FrameBefore)) **
    (MkSystemState (MkToyRuntime True False)
      (replaceBinding @{the (DecEq Nat) %search} 1 (MkFiber emptyConsumerComponent Root True emptyOwned (Reloading [] id (ProviderView 0 EmptyView))) (registry r193FrameBefore)) **
      (Refl, Refl)))

||| Moving that Retire first makes the very same Begin inapplicable. The
||| obstruction is the native retired bit, not external-root order.
export
0 r209OwnRetireBeforeBeginFails :
  (retiredFirst : SystemState Nat ToyKey ToyValue ToyRuntime String **
    (checkedApplyAction @{the (DecEq Nat) %search} @{the (DecEq ToyKey) %search} (ORetire 1) r193FrameBefore = Just (ORetireTag, retiredFirst),
     checkedApplyAction @{the (DecEq Nat) %search} @{the (DecEq ToyKey) %search} (LBegin 1) retiredFirst = Nothing))
r209OwnRetireBeforeBeginFails =
  (MkSystemState (MkToyRuntime True False)
    (replaceBinding @{the (DecEq Nat) %search} 1 (retireFiber (freshFiber emptyConsumerComponent Root)) (registry r193FrameBefore)) ** (Refl, Refl))

||| No aligned swapped pair with these labels can exist, regardless of the
||| proposed destinations/tags. Native evaluation determines the early state.
||| No AdjacentActorSwapSafety or whole-block refutation is claimed.
export
0 r209NoSwappedOwnRetire :
  {middle, last : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
  (retire : Transition r193FrameBefore middle) -> (activate : Transition middle last) ->
  AlignedTransitions Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
    (MoreTransitions retire (MoreTransitions activate NoTransitions)) ->
  transitionAction retire = ORetire 1 -> transitionAction activate = LBegin 1 -> Void
r209NoSwappedOwnRetire _ _ (AlignedStep action tag checked _ (AlignedStep rightAction rightTag rightChecked _ AlignedEnd)) retired began =
  case retired of
    Refl => case began of
      Refl => case r209OwnRetireBeforeBeginFails of
        (retiredFirst ** (early, fails)) =>
          case cong snd (justInjective (trans (sym checked) early)) of
            Refl => case trans (sym fails) rightChecked of Refl impossible
