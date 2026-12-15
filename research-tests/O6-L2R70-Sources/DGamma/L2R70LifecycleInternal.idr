module DGamma.L2R70LifecycleInternal

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory

%default total
%unbound_implicits off

||| A lifecycle label certifies that this very checked transition is
||| internal, regardless of its source/target or even its actor's parent.
export
0 lifecycleInternal : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {0 start, end : SystemState name key value world error} ->
  (edge : Transition start end) -> (0 live : isLifecycleAction (transitionAction edge) = True) ->
  RootOrchestrationStep ne edge -> Void
lifecycleInternal ne edge live (RootInsertStep label) = absurd (trans (sym (cong isLifecycleAction label)) live)
lifecycleInternal ne edge live (RootRetireStep _ _ _ label) = absurd (trans (sym (cong isLifecycleAction label)) live)
lifecycleInternal ne edge live (RootRemoveStep _ _ _ label) = absurd (trans (sym (cong isLifecycleAction label)) live)
