module DGamma.R268EdgeWord

import DGamma.Calculus

%default total
%unbound_implicits off

||| Read action and rule directly at every physical edge. Repeated
||| labels remain repeated, and no orchestration edge is filtered out.
public export
0 r268EdgeWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} ->
  Transitions first last -> List (Action name key value world error, RuleTag)
r268EdgeWord NoTransitions = []
r268EdgeWord (MoreTransitions edge rest) = (transitionAction edge, transitionTag edge) :: r268EdgeWord rest
