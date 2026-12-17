module DGamma.R262InspectExterior

import DGamma.Calculus
import DGamma.CP3
import DGamma.R262ExteriorViolation
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect the actual exterior, either proving exclusion or pointing to
||| its first selected lifecycle edge. Orchestration even on the selected
||| name is not a lifecycle hit.
public export
0 r262InspectExterior : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (owner : name) ->
  {first, last : SystemState name key value world error} -> (trace : Transitions first last) ->
  Either (R262ExteriorViolation owner trace) (NoLifecycleBy owner trace)
r262InspectExterior nameEq owner NoTransitions = Right NoLifecycleByEnd
r262InspectExterior nameEq owner (MoreTransitions edge rest) =
  case decEq (isLifecycleAction (transitionAction edge)) True of
    No other => carry (\life, _ => other life) (r262InspectExterior nameEq owner rest)
    Yes life => case decEq @{nameEq} (transitionActor edge) owner of
      No other => carry (\_, same => other same) (r262InspectExterior nameEq owner rest)
      Yes owned => Left (R262ExteriorHere edge rest life owned)
  where
    0 carry : (isLifecycleAction (transitionAction edge) = True -> Not (transitionActor edge = owner)) ->
      Either (R262ExteriorViolation owner rest) (NoLifecycleBy owner rest) ->
      Either (R262ExteriorViolation owner (MoreTransitions edge rest)) (NoLifecycleBy owner (MoreTransitions edge rest))
    carry skip (Left site) = Left (R262ExteriorLater edge rest skip site)
    carry skip (Right clear) = Right (NoLifecycleByStep edge rest skip clear)
