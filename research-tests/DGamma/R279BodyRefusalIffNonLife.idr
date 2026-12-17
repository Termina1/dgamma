module DGamma.R279BodyRefusalIffNonLife

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R279OriginalBodyAdvance

%default total
%unbound_implicits off

||| On the original installed body, R277's precise left criterion fails
||| exactly at non-lifecycle cells. This says nothing about admitting those
||| orchestration cells to a replay on either side of the swap.
public export
0 r279BodyRefusalIffNonLife :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner, forbidden : name) ->
  {first, before, afterState, last : SystemState name key value world error} -> (source : Transitions first last) ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner source) ->
  AlignedTransitions name key world error value nameEq keyEq source ->
  (edge : Transition before afterState) -> OccursIn edge (blockBody block) ->
  (Not (transitionAction edge = LAdvance owner,
     Either (transitionTag edge = LIterTag) (transitionTag edge = LFinishTag)) ->
       isLifecycleAction (transitionAction edge) = False,
   isLifecycleAction (transitionAction edge) = False ->
     Not (transitionAction edge = LAdvance owner,
       Either (transitionTag edge = LIterTag) (transitionTag edge = LFinishTag)))
r279BodyRefusalIffNonLife nameEq keyEq owner forbidden source block aligned edge member =
  (readLife (isLifecycleAction (transitionAction edge)) Refl,
   \nonLife, (request, _) => uninhabited (trans (sym nonLife) (cong isLifecycleAction request)))
  where
    0 readLife : (observed : Bool) -> isLifecycleAction (transitionAction edge) = observed ->
      Not (transitionAction edge = LAdvance owner,
        Either (transitionTag edge = LIterTag) (transitionTag edge = LFinishTag)) ->
      isLifecycleAction (transitionAction edge) = False
    readLife False exact rejects = exact
    readLife True exact rejects = void (rejects (r279OriginalBodyAdvance nameEq keyEq owner forbidden source block aligned edge member exact))
