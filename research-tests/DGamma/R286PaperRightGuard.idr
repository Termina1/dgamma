module DGamma.R286PaperRightGuard

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R259ActivationKind
import DGamma.R259ReadActivation
import DGamma.R281InspectReachedActivation

%default total
%unbound_implicits off

||| The actual native right guard accepts an owned paper activation. The
||| no-veto function is useful at an already observed physical refusal;
||| neither fact supplies the separate reached left or alias guard.
public export
0 r286PaperRightGuard :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (owner : name) ->
  {before, afterState : SystemState name key value world error} -> (edge : Transition before afterState) ->
  PaperActivationStep edge -> transitionActor edge = owner ->
  (Not (Either (PaperOrchestrationStep edge)
    (Either (r259ReadActivation (transitionAction edge) (transitionTag edge) = Nothing)
      (PaperActivationStep edge, Not (transitionActor edge = owner)))),
   (accepted : (PaperActivationStep edge, transitionActor edge = owner) **
     r281InspectReachedActivation nameEq owner edge = Right accepted))
r286PaperRightGuard {name} {key} {world} {error} {value} nameEq owner edge paper owns =
  (noVeto, consume (r281InspectReachedActivation nameEq owner edge) Refl)
  where
    0 Refusal : Type
    Refusal = Either (PaperOrchestrationStep edge)
      (Either (r259ReadActivation (transitionAction edge) (transitionTag edge) = Nothing)
        (PaperActivationStep edge, Not (transitionActor edge = owner)))

    0 active : PaperActivationStep edge -> isLifecycleAction (transitionAction edge) = True
    active (PaperBeginStep request _) = cong isLifecycleAction request
    active (PaperIterStep request _) = cong isLifecycleAction request
    active (PaperFinishStep request _) = cong isLifecycleAction request

    0 ordinary : PaperOrchestrationStep edge -> isLifecycleAction (transitionAction edge) = False
    ordinary (PaperInsertStep request) = cong isLifecycleAction request
    ordinary (PaperRetireStep request) = cong isLifecycleAction request
    ordinary (PaperRemoveStep request) = cong isLifecycleAction request

    0 atRule : (request, reached : Action name key value world error) -> (tag, actual : RuleTag) ->
      reached = request -> actual = tag ->
      Not (r259ReadActivation request tag = Nothing) -> Not (r259ReadActivation reached actual = Nothing)
    atRule _ _ _ _ Refl Refl knows = knows

    0 matches : PaperActivationStep edge -> Not (r259ReadActivation (transitionAction edge) (transitionTag edge) = Nothing)
    matches (PaperBeginStep {actor} request tag) =
      atRule (LBegin actor) (transitionAction edge) LBeginTag (transitionTag edge) request tag
        (\missing => nothingIsNotJust (sym missing))
    matches (PaperIterStep {actor} request tag) =
      atRule (LAdvance actor) (transitionAction edge) LIterTag (transitionTag edge) request tag
        (\missing => nothingIsNotJust (sym missing))
    matches (PaperFinishStep {actor} request tag) =
      atRule (LAdvance actor) (transitionAction edge) LFinishTag (transitionTag edge) request tag
        (\missing => nothingIsNotJust (sym missing))

    0 noVeto : Not Refusal
    noVeto (Left control) = absurd (trans (sym (ordinary control)) (active paper))
    noVeto (Right (Left missing)) = matches paper missing
    noVeto (Right (Right (_, alien))) = alien owns

    0 consume : (actual : Either Refusal (PaperActivationStep edge, transitionActor edge = owner)) ->
      (0 seen : r281InspectReachedActivation nameEq owner edge = actual) ->
      (accepted : (PaperActivationStep edge, transitionActor edge = owner) **
        r281InspectReachedActivation nameEq owner edge = Right accepted)
    consume (Left refused) _ = void (noVeto refused)
    consume (Right accepted) seen = (accepted ** seen)
