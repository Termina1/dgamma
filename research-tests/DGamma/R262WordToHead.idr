module DGamma.R262WordToHead

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R262NativeWord

%default total
%unbound_implicits off

||| Decompose one literal suffix into the consumed native word, the very
||| next labelled edge, and its entire unconsumed remainder.
public export
record R262WordToHead
  {name, key, world, error : Type} {value : key -> Type}
  {first, final : SystemState name key value world error}
  (suffix : Transitions first final)
  (word : List (Action name key value world error, RuleTag))
  (request : Action name key value world error) (tag : RuleTag) where
  constructor MkR262WordToHead
  wordEnd : SystemState name key value world error
  afterNext : SystemState name key value world error
  takenWord : Transitions first wordEnd
  nextEdge : Transition wordEnd afterNext
  unconsumed : Transitions afterNext final
  0 takenLabels : R262NativeWord takenWord word
  0 nextAction : transitionAction nextEdge = request
  0 nextRule : transitionTag nextEdge = tag
  0 suffixExact : appendTransitions takenWord (MoreTransitions nextEdge unconsumed) = suffix
