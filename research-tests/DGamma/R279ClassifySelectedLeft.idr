module DGamma.R279ClassifySelectedLeft

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19ExpandedCartesianSpike
import DGamma.R277SelectedPaperLeft
import DGamma.R279BodyRefusalIffNonLife
import DGamma.R279BodyOrchestrationAt
import DGamma.R279ReadBodyOrchestration

%default total
%unbound_implicits off

||| Inspect the real R277 left result once. Keep its negative witness and
||| certify its actual original orchestration role; preserve a positive
||| answer as the original labels, not as a new replay or placement license.
public export
0 r279ClassifySelectedLeft :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner, forbidden : name) ->
  {first, last : SystemState name key value world error} -> (source : Transitions first last) ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner source) ->
  AlignedTransitions name key world error value nameEq keyEq source ->
  Either
    (a : SystemState name key value world error ** b : SystemState name key value world error **
     edge : Transition a b **
     (OccursIn edge (blockBody block),
      Not (transitionAction edge = LAdvance owner,
        Either (transitionTag edge = LIterTag) (transitionTag edge = LFinishTag)),
      R279BodyOrchestrationAt block edge))
    (O19LocalLabels (O19OwnedPaperLabel owner) (actorBlockTrace block))
r279ClassifySelectedLeft nameEq keyEq owner forbidden source block aligned =
  case r277SelectedPaperLeft block of
    Right accepted => Right accepted
    Left (a ** b ** edge ** (member, refuses)) => Left (a ** b ** edge ** (member, refuses,
      r279ReadBodyOrchestration nameEq keyEq owner block aligned edge member
        (fst (r279BodyRefusalIffNonLife nameEq keyEq owner forbidden source block aligned edge member) refuses)))
