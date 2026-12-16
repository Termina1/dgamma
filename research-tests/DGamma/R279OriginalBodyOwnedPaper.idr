module DGamma.R279OriginalBodyOwnedPaper

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.CP5O19ExpandedCartesianSpike
import DGamma.R279BodyLifecycleOwner
import DGamma.R279OriginalBodyPaperBranch
import DGamma.R279OwnedPaperAtEdge

%default total
%unbound_implicits off

||| Only a lifecycle occurrence is classified here; orchestration in the
||| same original body is neither erased nor relabeled as paper activation.
public export
0 r279OriginalBodyOwnedPaper :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner, forbidden : name) ->
  {first, before, afterState, last : SystemState name key value world error} -> (source : Transitions first last) ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner source) ->
  AlignedTransitions name key world error value nameEq keyEq source ->
  (edge : Transition before afterState) -> OccursIn edge (blockBody block) ->
  isLifecycleAction (transitionAction edge) = True ->
  O19OwnedPaperLabel owner (transitionAction edge) (transitionTag edge)
r279OriginalBodyOwnedPaper nameEq keyEq owner forbidden source block aligned edge member life =
  r279OwnedPaperAtEdge edge owner
    (trans (sym (o19TransitionActorOwner edge)) (r279BodyLifecycleOwner block edge member life))
    (r279OriginalBodyPaperBranch nameEq keyEq owner forbidden source block aligned edge member life)
