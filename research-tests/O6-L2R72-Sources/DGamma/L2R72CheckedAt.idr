module DGamma.L2R72CheckedAt

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus

%default total
%unbound_implicits off

||| Only a successful invocation of the checked evaluator can populate
||| this record. The result can be emitted as an indexed Fired edge.
public export
record CheckedAt {name, key, world, error : Type} {value : key -> Type}
  (ne : DecEq name) (ke : DecEq key) (label : Action name key value world error)
  (before : SystemState name key value world error) where
  constructor MkCheckedAt
  resultTag : RuleTag
  resultState : SystemState name key value world error
  0 resultEquation : checkedApplyAction @{ne} @{ke} label before = Just (resultTag, resultState)
