module DGamma.L2R101CheckedWord

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3

%default total
%unbound_implicits off

||| A request-indexed view of literal Fired cells. The equalities are
||| the checks already stored by the input tape, not new trials.
public export
data CheckedWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 start, end : SystemState name key value world error} ->
  (0 run : Transitions start end) -> List (Action name key value world error, RuleTag) -> Type where
  WordEnd : {name, key, world, error : Type} -> {value : key -> Type} ->
    {0 state : SystemState name key value world error} -> CheckedWord (NoTransitions {state}) []
  WordStep : {name, key, world, error : Type} -> {value : key -> Type} ->
    {0 a, b, z : SystemState name key value world error} -> {0 tail : Transitions b z} ->
    {0 requests : List (Action name key value world error, RuleTag)} ->
    (ne : DecEq name) -> (ke : DecEq key) -> (action : Action name key value world error) -> (tag : RuleTag) ->
    (0 checked : checkedApplyAction @{ne} @{ke} action a = Just (tag, b)) ->
    CheckedWord tail requests ->
    CheckedWord (MoreTransitions (Fired {before = a} {afterState = b} ne ke action tag checked) tail) ((action, tag) :: requests)
