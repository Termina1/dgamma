module DGamma.R279ClassifyOriginalBodyEdge

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19ExpandedCartesianSpike
import DGamma.R279OriginalBodyOwnedPaper
import DGamma.R279InstalledNoOwnBegin
import DGamma.R279OwnedPaperAdvance
import DGamma.R279BodyOrchestrationAt
import DGamma.R279ReadBodyOrchestration

%default total
%unbound_implicits off

||| Source-driven classification at one exact member. An activation yields
||| its own paper label and strict-body Iter/Finish observation; an ordinary
||| control/registration keeps its native role instead. No replay is run.
public export
0 r279ClassifyOriginalBodyEdge :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner, forbidden : name) ->
  {first, before, afterState, last : SystemState name key value world error} -> (source : Transitions first last) ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner source) ->
  AlignedTransitions name key world error value nameEq keyEq source ->
  (edge : Transition before afterState) -> OccursIn edge (blockBody block) ->
  Either (R279BodyOrchestrationAt block edge)
    (O19OwnedPaperLabel owner (transitionAction edge) (transitionTag edge),
     (transitionAction edge = LAdvance owner,
      Either (transitionTag edge = LIterTag) (transitionTag edge = LFinishTag)))
r279ClassifyOriginalBodyEdge nameEq keyEq owner forbidden source block aligned edge member =
  readLife (isLifecycleAction (transitionAction edge)) Refl
  where
    0 readLife : (seen : Bool) -> isLifecycleAction (transitionAction edge) = seen ->
      Either (R279BodyOrchestrationAt block edge)
        (O19OwnedPaperLabel owner (transitionAction edge) (transitionTag edge),
         (transitionAction edge = LAdvance owner, Either (transitionTag edge = LIterTag) (transitionTag edge = LFinishTag)))
    readLife False exact = Left (r279ReadBodyOrchestration nameEq keyEq owner block aligned edge member exact)
    readLife True exact = readLabel (r279OriginalBodyOwnedPaper nameEq keyEq owner forbidden source block aligned edge member exact)
      where
        0 readLabel : O19OwnedPaperLabel owner (transitionAction edge) (transitionTag edge) ->
          Either (R279BodyOrchestrationAt block edge)
            (O19OwnedPaperLabel owner (transitionAction edge) (transitionTag edge),
             (transitionAction edge = LAdvance owner, Either (transitionTag edge = LIterTag) (transitionTag edge = LFinishTag)))
        readLabel label = Right (label, r279OwnedPaperAdvance label
          (r279InstalledNoOwnBegin nameEq keyEq owner (blockBodyInstalled block) member))
