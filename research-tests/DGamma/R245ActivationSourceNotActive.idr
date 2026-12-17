module DGamma.R245ActivationSourceNotActive

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O20BeginObservationSpike
import Decidable.Equality

%default total
%unbound_implicits off

||| All three paper activation rules start at an installed registry row
||| which cannot resolve as a provider: Begin starts Inactive, and Iter or
||| Finish start Reloading. The actual row is inverted from the checked rule.
public export
0 r245ActivationSourceNotActive :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (before, afterState : SystemState name key value world error) ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  (checked : checkedApplyAction @{nameEq} @{keyEq} action before = Just (tag, afterState)) ->
  PaperActivationStep (Fired {before} {afterState} nameEq keyEq action tag checked) ->
  (fiber : Fiber name key value world error **
    (lookupFiber @{nameEq} (actionOwner action) (registry before) = Just fiber, isActive (fiberLifecycle fiber) = False))
r245ActivationSourceNotActive {name} {key} {world} {error} {value}
  nameEq keyEq before afterState action tag checked paper = case paper of
    PaperBeginStep {actor} request rule => case request of
      Refl => case rule of
        Refl => fromBegin actor (o20ObserveActualBegin nameEq keyEq actor before afterState (MkBeginStep checked))
    PaperIterStep {actor} request rule => case request of
      Refl => case rule of
        Refl => fromIter actor (advanceStructureTheorem nameEq keyEq actor before afterState LIterTag
          (checkedActionProjects nameEq keyEq (LAdvance actor) before afterState LIterTag checked))
    PaperFinishStep {actor} request rule => case request of
      Refl => case rule of
        Refl => fromFinish actor (advanceStructureTheorem nameEq keyEq actor before afterState LFinishTag
          (checkedActionProjects nameEq keyEq (LAdvance actor) before afterState LFinishTag checked))
  where
    0 fromBegin : (actor : name) -> O20BeginObservation name key world error value nameEq keyEq actor before afterState ->
      (fiber : Fiber name key value world error **
        (lookupFiber @{nameEq} actor (registry before) = Just fiber, isActive (fiberLifecycle fiber) = False))
    fromBegin actor (MkO20BeginObservation component parent table view found _ _) =
      (MkFiber component parent False table (Inactive Nothing) ** (found, Refl))

    0 fromIter : (actor : name) -> AdvanceStructure name key world error value nameEq keyEq actor LIterTag before afterState ->
      (fiber : Fiber name key value world error **
        (lookupFiber @{nameEq} actor (registry before) = Just fiber, isActive (fiberLifecycle fiber) = False))
    fromIter actor (IterAdvance fiber found (_ ** (_ ** (_ ** (life, _)))) _) = (fiber ** (found, rewrite life in Refl))

    0 fromFinish : (actor : name) -> AdvanceStructure name key world error value nameEq keyEq actor LFinishTag before afterState ->
      (fiber : Fiber name key value world error **
        (lookupFiber @{nameEq} actor (registry before) = Just fiber, isActive (fiberLifecycle fiber) = False))
    fromFinish actor (FinishAdvance fiber found (_ ** (_ ** (_ ** (life, _)))) _) = (fiber ** (found, rewrite life in Refl))
