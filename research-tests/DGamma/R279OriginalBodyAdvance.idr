module DGamma.R279OriginalBodyAdvance

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R279OriginalBodyOwnedPaper
import DGamma.R279InstalledNoOwnBegin
import DGamma.R279OwnedPaperAdvance

%default total
%unbound_implicits off

||| A lifecycle cell strictly inside the original installed body is an
||| owned Iter or Finish. Opening Begin is not a body cell and is not used.
public export
0 r279OriginalBodyAdvance :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner, forbidden : name) ->
  {first, before, afterState, last : SystemState name key value world error} -> (source : Transitions first last) ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner source) ->
  AlignedTransitions name key world error value nameEq keyEq source ->
  (edge : Transition before afterState) -> OccursIn edge (blockBody block) ->
  isLifecycleAction (transitionAction edge) = True ->
  (transitionAction edge = LAdvance owner,
    Either (transitionTag edge = LIterTag) (transitionTag edge = LFinishTag))
r279OriginalBodyAdvance nameEq keyEq owner forbidden source block aligned edge member life =
  r279OwnedPaperAdvance (r279OriginalBodyOwnedPaper nameEq keyEq owner forbidden source block aligned edge member life)
    (r279InstalledNoOwnBegin nameEq keyEq owner (blockBodyInstalled block) member)
