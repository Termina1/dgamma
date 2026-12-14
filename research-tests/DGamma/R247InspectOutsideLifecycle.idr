module DGamma.R247InspectOutsideLifecycle

import DGamma.Calculus
import DGamma.CP3
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect all native exterior cells; a matching selected lifecycle
||| action rejects, while orchestration (even on that name) is allowed.
public export
0 r247InspectOutsideLifecycle :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (selected : name) ->
  {first, end : SystemState name key value world error} ->
  (trace : Transitions first end) -> Maybe (NoLifecycleBy selected trace)
r247InspectOutsideLifecycle nameEq selected NoTransitions = Just NoLifecycleByEnd
r247InspectOutsideLifecycle nameEq selected (MoreTransitions step rest) =
  case r247InspectOutsideLifecycle nameEq selected rest of
    Nothing => Nothing
    Just tail => case decEq (isLifecycleAction (transitionAction step)) True of
      No other => Just (NoLifecycleByStep step rest (\life, _ => other life) tail)
      Yes _ => case decEq @{nameEq} (transitionActor step) selected of
        No other => Just (NoLifecycleByStep step rest (\_ => other) tail)
        Yes _ => Nothing
