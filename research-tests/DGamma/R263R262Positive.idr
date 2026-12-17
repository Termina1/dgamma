module DGamma.R263R262Positive

import DGamma.Calculus
import DGamma.CP3
import DGamma.R262BuildRestrictedBlock
import DGamma.R262ExteriorExcludesClear
import DGamma.R262OpenedCore
import DGamma.R262RestrictedObstruction
import DGamma.R262TargetCut
import DGamma.R263PositiveAtCut
import Decidable.Equality

%default total
%unbound_implicits off

||| Prove the existing R262 constructor decision actually returns Right.
||| No replacement constructor or endpoint assertion is used in this lemma.
public export
0 r263R262Positive : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner : name) ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {word : List (Action name key value world error, RuleTag)} -> {position : Nat} ->
  {root : name} -> {component : Component key value world error} ->
  (cut : R262TargetCut tape position word root component) ->
  (opened : R262OpenedCore nameEq keyEq owner (targetCore cut)) ->
  NoLifecycleBy owner (targetBefore cut) ->
  NoLifecycleBy owner (MoreTransitions (targetRootEdge cut) (targetAfterRoot cut)) ->
  supportedActiveAt {name} {key} {value} {world} {error} @{nameEq} owner final = True ->
  (positive : R263PositiveAtCut nameEq keyEq owner cut **
    r262BuildRestrictedBlock nameEq keyEq owner cut opened = Right positive)
r263R262Positive nameEq keyEq owner cut opened prefixClear suffixClear active =
  observe (r262BuildRestrictedBlock nameEq keyEq owner cut opened) Refl
  where
    0 observe : (observed : Either (R262RestrictedObstruction nameEq owner (targetBefore cut)
      (MoreTransitions (targetRootEdge cut) (targetAfterRoot cut))) (R263PositiveAtCut nameEq keyEq owner cut)) ->
      r262BuildRestrictedBlock nameEq keyEq owner cut opened = observed ->
      (positive : R263PositiveAtCut nameEq keyEq owner cut **
        r262BuildRestrictedBlock nameEq keyEq owner cut opened = Right positive)
    observe (Right positive) actual = (positive ** actual)
    observe (Left (R262EarlierLifecycle hit)) _ = void (r262ExteriorExcludesClear hit prefixClear)
    observe (Left (R262LaterLifecycle hit)) _ = void (r262ExteriorExcludesClear hit suffixClear)
    observe (Left (R262FinalUnsupported inactive)) _ = case trans (sym inactive) active of Refl impossible
