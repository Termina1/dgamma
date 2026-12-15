module DGamma.R262TargetCut

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R262NativeWord

%default total
%unbound_implicits off

||| Native decomposition of the terminal tape at the activation and its
||| pending root. The suffix after the root is not constrained by the word.
public export
record R262TargetCut
  {name, key, world, error : Type} {value : key -> Type}
  {initial, final : SystemState name key value world error}
  (tape : Transitions initial final) (position : Nat)
  (word : List (Action name key value world error, RuleTag))
  (root : name) (component : Component key value world error) where
  constructor MkR262TargetCut
  leftCut : SystemState name key value world error
  rightCut : SystemState name key value world error
  rootEnd : SystemState name key value world error
  targetBefore : Transitions initial leftCut
  targetCore : Transitions leftCut rightCut
  targetRootEdge : Transition rightCut rootEnd
  targetAfterRoot : Transitions rootEnd final
  0 targetBeforeCount : transitionCount targetBefore = position
  0 targetCoreWord : R262NativeWord targetCore word
  0 targetRootAction : transitionAction targetRootEdge = OInsert root Root component
  0 targetRootRule : transitionTag targetRootEdge = OInsertTag
  0 targetCutExact : appendTransitions targetBefore
    (appendTransitions targetCore (MoreTransitions targetRootEdge targetAfterRoot)) = tape
