module DGamma.R277SelectedPaperLeft

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19ExpandedCartesianSpike
import DGamma.CP5O19OneSidedColumnsSpike
import DGamma.R277PaperBodyLabels

%default total
%unbound_implicits off

||| The Begin comes from the actual selected block opening. The remaining
||| labels use that block's body edges, not its core grammar or action word.
public export
0 r277SelectedPaperLeft :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq, keyEq : _} -> {owner : name} ->
  {first, last : SystemState name key value world error} -> {source : Transitions first last} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner source) ->
  Either
    (a : SystemState name key value world error **
     b : SystemState name key value world error **
     edge : Transition a b **
     (OccursIn edge (blockBody block),
      Not (transitionAction edge = LAdvance owner,
        Either (transitionTag edge = LIterTag) (transitionTag edge = LFinishTag))))
    (O19LocalLabels (O19OwnedPaperLabel owner) (actorBlockTrace block))
r277SelectedPaperLeft {nameEq} block =
  case r277PaperBodyLabels nameEq owner (blockBody block) of
    Left veto => Left veto
    Right inspect => Right (o19OneSidedNativeLabels (O19OwnedPaperLabel owner) (includeOpening inspect))
  where
    0 includeOpening :
      ({a, b : SystemState name key value world error} -> (edge : Transition a b) ->
        OccursIn edge (blockBody block) -> O19OwnedPaperLabel owner (transitionAction edge) (transitionTag edge)) ->
      {a, b : SystemState name key value world error} -> (edge : Transition a b) ->
      OccursIn edge (actorBlockTrace block) -> O19OwnedPaperLabel owner (transitionAction edge) (transitionTag edge)
    includeOpening inspect _ OccursHere = OwnedBeginLabel
    includeOpening inspect edge (OccursLater there) = inspect edge there
