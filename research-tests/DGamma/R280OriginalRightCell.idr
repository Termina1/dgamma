module DGamma.R280OriginalRightCell

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19ExpandedCartesianSpike
import DGamma.R279BodyOrchestrationAt
import DGamma.R279ClassifyOriginalBodyEdge

%default total
%unbound_implicits off

||| Read the supplied opposite occurrence in the original selected block.
||| Its opening is the authentic Begin; a strict-body cell is read at the
||| same membership, including orchestration rather than just its label.
public export
0 r280OriginalRightCell :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (rightOwner, leftOwner : name) ->
  {first, before, afterState, last : SystemState name key value world error} -> (source : Transitions first last) ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source) ->
  AlignedTransitions name key world error value nameEq keyEq source ->
  (edge : Transition before afterState) -> OccursIn edge (actorBlockTrace block) ->
  Either (R279BodyOrchestrationAt block edge) (PaperActivationStep edge, transitionActor edge = rightOwner)
r280OriginalRightCell nameEq keyEq rightOwner leftOwner source block aligned _ OccursHere =
  Right (o19PaperFromLabel (beginTransition (blockOpening block)) (LBegin rightOwner) LBeginTag Refl Refl OwnedBeginLabel)
r280OriginalRightCell nameEq keyEq rightOwner leftOwner source block aligned edge (OccursLater member) =
  case r279ClassifyOriginalBodyEdge nameEq keyEq rightOwner leftOwner source block aligned edge member of
    Left role => Left role
    Right (label, _) => Right (o19PaperFromLabel edge (transitionAction edge) (transitionTag edge) Refl Refl label)
