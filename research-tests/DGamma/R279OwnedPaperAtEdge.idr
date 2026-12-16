module DGamma.R279OwnedPaperAtEdge

import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ExpandedCartesianSpike

%default total
%unbound_implicits off

||| Join paper classification and native ownership on the same transition.
||| The action and the rule tag come from that very classification.
public export
0 r279OwnedPaperAtEdge :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {before, afterState : SystemState name key value world error} ->
  (edge : Transition before afterState) -> (owner : name) ->
  actionOwner (transitionAction edge) = owner -> PaperActivationStep edge ->
  O19OwnedPaperLabel owner (transitionAction edge) (transitionTag edge)
r279OwnedPaperAtEdge edge owner owned (PaperBeginStep request tag) =
  replace {p = O19OwnedPaperLabel owner (transitionAction edge)} (sym tag)
    (replace {p = \action => O19OwnedPaperLabel owner action LBeginTag}
      (sym (trans request (cong LBegin (trans (sym (cong actionOwner request)) owned)))) OwnedBeginLabel)
r279OwnedPaperAtEdge edge owner owned (PaperIterStep request tag) =
  replace {p = O19OwnedPaperLabel owner (transitionAction edge)} (sym tag)
    (replace {p = \action => O19OwnedPaperLabel owner action LIterTag}
      (sym (trans request (cong LAdvance (trans (sym (cong actionOwner request)) owned)))) OwnedIterLabel)
r279OwnedPaperAtEdge edge owner owned (PaperFinishStep request tag) =
  replace {p = O19OwnedPaperLabel owner (transitionAction edge)} (sym tag)
    (replace {p = \action => O19OwnedPaperLabel owner action LFinishTag}
      (sym (trans request (cong LAdvance (trans (sym (cong actionOwner request)) owned)))) OwnedFinishLabel)
