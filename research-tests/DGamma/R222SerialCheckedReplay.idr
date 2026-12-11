module DGamma.R222SerialCheckedReplay

import DGamma.CP3
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.R222MacroOccurrence
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

public export
macroNativeWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first, end : SystemState name key value world error} -> Transitions first end ->
  List (Action name key value world error)
macroNativeWord NoTransitions = []
macroNativeWord (MoreTransitions (Fired _ _ action _ _) rest) = action :: macroNativeWord rest

||| Consume one checked evaluator observation at a time; the recursive call
||| gets the actual reached state. Rejection has no fallback transition and
||| supplies no theorem of impossibility of another route.
export
macroReplayRequests : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (start : SystemState name key value world error) ->
  (schedule : List (Action name key value world error)) ->
  Maybe (end : SystemState name key value world error ** trace : Transitions start end **
    macroNativeWord trace = schedule)
macroReplayRequests nameEq keyEq start [] = Just (start ** (NoTransitions ** Refl))
macroReplayRequests {name} {key} {world} {error} {value} nameEq keyEq start (action :: rest) =
  observe (checkedApplyAction @{nameEq} @{keyEq} action start) Refl
  where
    observe : (actual : Maybe (RuleTag, SystemState name key value world error)) ->
      checkedApplyAction @{nameEq} @{keyEq} action start = actual ->
      Maybe (end : SystemState name key value world error ** trace : Transitions start end **
        macroNativeWord trace = action :: rest)
    observe Nothing _ = Nothing
    observe (Just (tag, middle)) evaluated = case macroReplayRequests nameEq keyEq middle rest of
      Nothing => Nothing
      Just (last ** (reached ** word)) => Just (last **
        (MoreTransitions (Fired nameEq keyEq action tag evaluated) reached ** cong (action ::) word))
