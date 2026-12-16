module DGamma.L2R104ObserveCheckedTarget

import Data.DPair
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus

%default total
%unbound_implicits off

||| Evaluate one deterministic checked edge at its known runtime source.
||| The target is the observed runtime value; the stored checked equation
||| only rules out Nothing and identifies the observed target with the index.
export
observeCheckedTarget : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 target : SystemState name key value world error} -> (source : SystemState name key value world error) ->
  Transition source target -> Subset (SystemState name key value world error) (\actual => actual = target)
observeCheckedTarget {target} source (Fired ne ke action tag checked) =
  readTarget (checkedApplyAction @{ne} @{ke} action source) checked
  where
    0 sameTarget : {x, y : RuleTag} -> {0 l, r : SystemState name key value world error} ->
      Just (x, l) = Just (y, r) -> l = r
    sameTarget Refl = Refl

    readTarget : (observed : Maybe (RuleTag, SystemState name key value world error)) ->
      (0 matches : observed = Just (tag, target)) ->
      Subset (SystemState name key value world error) (\actual => actual = target)
    readTarget Nothing Refl impossible
    readTarget (Just (actualTag, actual)) matches = Element actual (sameTarget matches)
