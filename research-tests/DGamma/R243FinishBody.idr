module DGamma.R243FinishBody

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import Data.Bool
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| A dictionary-aligned checked Finish is a one-edge production core.
||| Its actual LAdvance equation supplies both installed endpoints.
public export
0 r243FinishBody :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {before, afterState : SystemState name key value world error} ->
  (checked : checkedApplyAction @{nameEq} @{keyEq} (LAdvance actor) before = Just (LFinishTag, afterState)) ->
  (InstalledTrace name key world error value nameEq keyEq actor
     (MoreTransitions (Fired {before} {afterState} nameEq keyEq (LAdvance actor) LFinishTag checked) (NoTransitions {state = afterState})),
   ActorLifecycleOnly nameEq actor
     (MoreTransitions (Fired {before} {afterState} nameEq keyEq (LAdvance actor) LFinishTag checked) (NoTransitions {state = afterState})))
r243FinishBody {name} {key} {world} {error} {value} nameEq keyEq actor {before} {afterState} checked =
  build (checkedActionProjects nameEq keyEq (LAdvance actor) before afterState LFinishTag checked)
  where
    0 finalInstalled : (observed : Maybe (Fiber name key value world error)) ->
      lookupFiber @{nameEq} actor (registry afterState) = observed ->
      activeEndpoint @{nameEq} actor afterState = True -> installedAt @{nameEq} actor afterState = True
    finalInstalled Nothing found active =
      void (uninhabited (trans (sym notActive) active))
      where
        0 notActive : activeEndpoint @{nameEq} actor afterState = False
        notActive = rewrite found in Refl
    finalInstalled (Just (MkFiber component parent flag table (Inactive outcome))) found active =
      void (uninhabited (trans (sym notActive) active))
      where
        0 notActive : activeEndpoint @{nameEq} actor afterState = False
        notActive = rewrite found in Refl
    finalInstalled (Just (MkFiber component parent flag table (Reloading rest accumulator view))) found active =
      void (uninhabited (trans (sym notActive) active))
      where
        0 notActive : activeEndpoint @{nameEq} actor afterState = False
        notActive = rewrite found in Refl
    finalInstalled (Just (MkFiber component parent flag table (Active accumulator view))) found active =
      installedAtFound nameEq actor afterState (MkFiber component parent flag table (Active accumulator view)) found
    finalInstalled (Just (MkFiber component parent flag table (Unloading accumulator view outcome))) found active =
      void (uninhabited (trans (sym notActive) active))
      where
        0 notActive : activeEndpoint @{nameEq} actor afterState = False
        notActive = rewrite found in Refl

    0 readActive : AdvanceStructure name key world error value nameEq keyEq actor LFinishTag before afterState ->
      installedAt @{nameEq} actor afterState = True
    readActive (FinishAdvance fiber found decoded active) =
      finalInstalled (lookupFiber @{nameEq} actor (registry afterState)) Refl active

    0 build : applyAction @{nameEq} @{keyEq} (LAdvance actor) before = Just (LFinishTag, afterState) ->
      (InstalledTrace name key world error value nameEq keyEq actor
         (MoreTransitions (Fired {before} {afterState} nameEq keyEq (LAdvance actor) LFinishTag checked) (NoTransitions {state = afterState})),
       ActorLifecycleOnly nameEq actor
         (MoreTransitions (Fired {before} {afterState} nameEq keyEq (LAdvance actor) LFinishTag checked) (NoTransitions {state = afterState})))
    build raw =
      (InstalledStep (LAdvance actor) LFinishTag checked NoTransitions
        (lAdvanceStartsInstalled nameEq keyEq actor before afterState LFinishTag raw)
        (InstalledEnd (readActive (advanceStructureTheorem nameEq keyEq actor before afterState LFinishTag raw))),
       ActorWithoutForcedRoots _ (CoreLifecycleStep (Fired nameEq keyEq (LAdvance actor) LFinishTag checked)
         NoTransitions Refl Refl CoreLifecycleEnd))
