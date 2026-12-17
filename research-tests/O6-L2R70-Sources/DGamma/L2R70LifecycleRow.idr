module DGamma.L2R70LifecycleRow

import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5RetiredFlagEvaluationSpike
import DGamma.L2R24Lifetime

%default total
%unbound_implicits off

||| Native Begin/Finish retain the actor's parent, component and retired
||| flag. Read the actual target fiber instead of guessing its lifecycle.
export
0 lifecycleRow : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (action : Action name key value world error) -> (tag : RuleTag) ->
  (0 active : isLifecycleAction action = True) -> (a, b : SystemState name key value world error) ->
  (source : Fiber name key value world error) ->
  (0 found : lookupFiber @{ne} (actionOwner action) (registry a) = Just source) ->
  (0 checked : checkedApplyAction @{ne} @{ke} action a = Just (tag, b)) ->
  (row : Fiber name key value world error **
    (lookupFiber @{ne} (actionOwner action) (registry b) = Just row,
     fiberParent row = fiberParent source, fiberComponent row = fiberComponent source, retired row = retired source))
lifecycleRow {name} {key} {world} {error} {value} ne ke action tag active a b source found checked =
  case rawLifecycleRetiredFlags name key world error value ne ke action active a b tag source found
    (checkedActionProjects ne ke action a b tag checked) of
    (row ** (at, flag)) => case declaration row at of
      (parent, component) => (row ** (at, parent, component, flag))
  where
    0 declaration : (row : Fiber name key value world error) ->
      (0 at : lookupFiber @{ne} (actionOwner action) (registry b) = Just row) ->
      (fiberParent row = fiberParent source, fiberComponent row = fiberComponent source)
    declaration row at = (cong fst full, cong snd full)
      where
        0 leftPresent : Not (declarationAt ne (actionOwner action) a = Nothing)
        leftPresent empty = nothingIsNotJust (trans (sym empty) (cong declarationView found))

        0 rightPresent : Not (declarationAt ne (actionOwner action) b = Nothing)
        rightPresent empty = nothingIsNotJust (trans (sym empty) (cong declarationView at))

        0 full : (fiberParent row, fiberComponent row) = (fiberParent source, fiberComponent source)
        full = justInjective (trans (sym (cong declarationView at))
          (trans (nativeStepRetainsStatic ne (actionOwner action) (Fired ne ke action tag checked) leftPresent rightPresent)
            (cong declarationView found)))
