module DGamma.L2R59ForeignSupportedStep

import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3

%default total
%unbound_implicits off

||| Lift production's actor-local registry update to the executable CP3
||| activity bit. This does not frame the world, provider resolution or iterators.
export
0 checkedForeignKeepsActivity : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (selected : name) ->
  (action : Action name key value world error) -> (0 foreign : Not (selected = actionOwner action)) ->
  (before, after : SystemState name key value world error) -> (tag : RuleTag) ->
  (0 checked : checkedApplyAction @{ne} @{ke} action before = Just (tag, after)) ->
  supportedActiveAt @{ne} selected after = supportedActiveAt @{ne} selected before
checkedForeignKeepsActivity {name} {key} {world} {error} {value}
  ne ke selected action foreign before after tag checked =
  trans (observe after (lookupFiber @{ne} selected (registry before)) readsSame)
    (sym (observe before (lookupFiber @{ne} selected (registry before)) Refl))
  where
    0 readActive : Maybe (Fiber name key value world error) -> Bool
    readActive Nothing = False
    readActive (Just cell) = isActive (fiberLifecycle cell)

    0 readsSame : lookupFiber {name} {key} {world} {error} {value} @{ne} selected (registry after) =
      lookupFiber {name} {key} {world} {error} {value} @{ne} selected (registry before)
    readsSame = systemLocalUpdateForeign ne selected (actionOwner action) foreign before after
      (applyActionLocalUpdate ne ke action before after tag
        (checkedActionProjects ne ke action before after tag checked))

    0 observe : (state : SystemState name key value world error) ->
      (row : Maybe (Fiber name key value world error)) ->
      (0 found : lookupFiber {name} {key} {world} {error} {value} @{ne} selected (registry state) = row) ->
      supportedActiveAt @{ne} selected state = readActive row
    observe state Nothing found = rewrite found in Refl
    observe state (Just fiber) found = rewrite found in Refl
