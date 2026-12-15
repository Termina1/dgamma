module DGamma.R265ClassifyCoreHead

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R247LocatedCheckedEquation
import DGamma.R264LocatedHead
import DGamma.R264CoreCell
import DGamma.R265ActiveAt
import DGamma.R265ActiveLifecycleIsLeave
import DGamma.R265PostFinishCell
import Decidable.Equality

%default total
%unbound_implicits off

||| Refine the core reader's actual lifecycle head using the true
||| post-Finish state; retain each checked child row unchanged.
public export
0 r265ClassifyCoreHead : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner : name) ->
  {before, next, final : SystemState name key value world error} ->
  (edge : Transition before next) -> (rest : Transitions next final) ->
  R265ActiveAt nameEq owner before ->
  AlignedTransitions name key world error value nameEq keyEq (MoreTransitions edge rest) ->
  R264CoreCell nameEq keyEq owner edge -> R265PostFinishCell nameEq keyEq owner edge
r265ClassifyCoreHead nameEq keyEq owner {before} {next} edge rest row aligned (R264CoreLife active owned) =
  R265LeaveCell (trans (r265ActiveLifecycleIsLeave nameEq keyEq before next (transitionAction edge)
    (replace {p = \actor => R265ActiveAt nameEq actor before}
      (trans (sym owned) (o19TransitionActorOwner edge)) row) active (transitionTag edge)
    (r247LocatedCheckedEquation nameEq keyEq aligned (r264LocatedHead edge rest Refl)))
    (cong LLeave (trans (sym (o19TransitionActorOwner edge)) owned)))
r265ClassifyCoreHead _ _ _ _ _ _ _ (R264CoreChildRegistration child component row) = R265InsertCell child component row
r265ClassifyCoreHead _ _ _ _ _ _ _ (R264CoreChildControl child LocalRetire row) = R265RetireCell child row
r265ClassifyCoreHead _ _ _ _ _ _ _ (R264CoreChildControl child LocalRemove row) = R265RemoveCell child row
