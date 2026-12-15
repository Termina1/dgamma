module DGamma.L2R72CommonExternalPrefix

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R72ClassifyExternal

%default total
%unbound_implicits off

||| Preserve the unchanged physical prefix, including all its native
||| root controls. Classify them at their actual source on the shared tape.
export
0 commonExternalPrefix : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, cut, oldEnd, newEnd : SystemState name key value world error} ->
  (ne : DecEq name) -> (front : Transitions first cut) ->
  (oldTail : Transitions cut oldEnd) -> (newTail : Transitions cut newEnd) ->
  SameExternalOrchestration ne oldTail newTail ->
  SameExternalOrchestration ne (appendTransitions front oldTail) (appendTransitions front newTail)
commonExternalPrefix ne NoTransitions oldTail newTail same = same
commonExternalPrefix ne (MoreTransitions edge later) oldTail newTail same =
  case classifyExternal ne edge of
    Yes root => MatchExternalInput (transitionAction edge)
      edge (appendTransitions later oldTail) root edge (appendTransitions later newTail) root Refl Refl
      (commonExternalPrefix ne later oldTail newTail same)
    No internal => SkipLeftInternal edge (appendTransitions later oldTail) internal
      (SkipRightInternal edge (appendTransitions later newTail) internal
        (commonExternalPrefix ne later oldTail newTail same))
