module DGamma.R264ClearFromOccurrences

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory

%default total
%unbound_implicits off

||| All native cells being non-lifecycle implies the owner-specific CP3
||| exterior field without any additional decision on names.
public export
0 r264ClearFromOccurrences : {name, key, world, error : Type} -> {value : key -> Type} ->
  {owner : name} -> {first, final : SystemState name key value world error} ->
  (tape : Transitions first final) ->
  ({before, afterState : SystemState name key value world error} ->
    (edge : Transition before afterState) -> OccursIn edge tape ->
    isLifecycleAction (transitionAction edge) = False) ->
  NoLifecycleBy owner tape
r264ClearFromOccurrences NoTransitions _ = NoLifecycleByEnd
r264ClearFromOccurrences (MoreTransitions edge rest) safe =
  NoLifecycleByStep edge rest
    (\life, _ => case trans (sym (safe edge OccursHere)) life of Refl impossible)
    (r264ClearFromOccurrences rest (\hit, there => safe hit (OccursLater there)))
