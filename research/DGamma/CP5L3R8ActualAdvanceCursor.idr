module DGamma.CP5L3R8ActualAdvanceCursor

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R8AdvanceYieldCursor
import DGamma.CP5L3R8FiberYieldCursor
import DGamma.CP5L3R8YieldCursorAt
import DGamma.Core
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Read back the cursor on precisely the states of an actual L-Advance.
||| For L-Iter it drops the executed head, not the first matching tag.
export
0 l3r8ActualAdvanceCursor :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  (before, afterState : SystemState name key value world error) -> (tag : RuleTag) ->
  (0 actual : applyAction @{nameEq} @{keyEq} (LAdvance actor) before = Just (tag, afterState)) ->
  l3r8YieldCursorAt nameEq actor afterState = l3r8AdvanceYieldCursor tag (l3r8YieldCursorAt nameEq actor before)
l3r8ActualAdvanceCursor {name} {key} {world} {error} {value}
  nameEq keyEq actor before@(MkSystemState ambient source) afterState tag actual =
  observe (lookupFiber @{nameEq} actor source) Refl
  where
    0 missing : applyAction @{nameEq} @{keyEq} (LAdvance actor) before = Nothing ->
      l3r8YieldCursorAt nameEq actor afterState = l3r8AdvanceYieldCursor tag (l3r8YieldCursorAt nameEq actor before)
    missing exact = case trans (sym exact) actual of Refl impossible

    0 landed : (old, next : Fiber name key value world error) -> (output : world) -> (kind : RuleTag) ->
      (0 found : lookupFiber @{nameEq} actor source = Just old) ->
      (0 computed : applyAction @{nameEq} @{keyEq} (LAdvance actor) before =
        Just (kind, MkSystemState output (replaceBinding @{nameEq} actor next source))) ->
      l3r8FiberYieldCursor next = l3r8AdvanceYieldCursor kind (l3r8FiberYieldCursor old) ->
      l3r8YieldCursorAt nameEq actor afterState = l3r8AdvanceYieldCursor tag (l3r8YieldCursorAt nameEq actor before)
    landed old next output kind found computed cursor =
      case justInjective (trans (sym computed) actual) of
        Refl => rewrite lookupReplacedFiber @{nameEq} actor old next source found in rewrite found in cursor

    0 observe : (observed : Maybe (Fiber name key value world error)) ->
      (0 found : lookupFiber @{nameEq} actor source = observed) ->
      l3r8YieldCursorAt nameEq actor afterState = l3r8AdvanceYieldCursor tag (l3r8YieldCursorAt nameEq actor before)
    observe Nothing found = missing (rewrite found in Refl)
    observe (Just (MkFiber _ _ _ _ (Inactive _))) found = missing (rewrite found in Refl)
    observe (Just (MkFiber _ _ _ _ (Active _ _))) found = missing (rewrite found in Refl)
    observe (Just (MkFiber _ _ _ _ (Unloading _ _ _))) found = missing (rewrite found in Refl)
    observe (Just old@(MkFiber component parent retiredFlag table (Reloading [] accumulator view))) found =
      emptyResult (targetMatches @{nameEq} (targetFiber @{nameEq} @{keyEq} old source) view) Refl
      where
        0 emptyResult : (target : Bool) -> targetMatches @{nameEq} (targetFiber @{nameEq} @{keyEq} old source) view = target ->
          l3r8YieldCursorAt nameEq actor afterState = l3r8AdvanceYieldCursor tag (l3r8YieldCursorAt nameEq actor before)
        emptyResult True exact = landed old (setFiberLifecycle old (Active accumulator view)) ambient LFinishTag
          found (rewrite found in rewrite exact in Refl) Refl
        emptyResult False exact = landed old (setFiberLifecycle old (Unloading accumulator view Nothing)) ambient LDivertTag
          found (rewrite found in rewrite exact in Refl) Refl
    observe (Just old@(MkFiber component parent retiredFlag table (Reloading (step :: rest) accumulator view))) found =
      resolved (resolveCommittedValues {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
        (dependencies (componentDependencies component)) view source) Refl
      where
        origin : LocalState key value world (componentProvisions component)
        origin = MkLocalState ambient (restrictOwnedPreservingOrder @{keyEq} (componentProvisions component) (ownedValues table))

        0 resolved : (capability : Maybe (DepValues key value (dependencies (componentDependencies component)))) ->
          (0 resolveExact : resolveCommittedValues {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
            (dependencies (componentDependencies component)) view source = capability) ->
          l3r8YieldCursorAt nameEq actor afterState = l3r8AdvanceYieldCursor tag (l3r8YieldCursorAt nameEq actor before)
        resolved Nothing resolveExact = missing (rewrite found in rewrite resolveExact in Refl)
        resolved (Just capability) resolveExact = ran (runStepEffect step capability origin) Refl
          where
            0 ran : (outcome : Either error (LocalState key value world (componentProvisions component),
              LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component))) ->
              (0 runExact : runStepEffect step capability origin = outcome) ->
              l3r8YieldCursorAt nameEq actor afterState = l3r8AdvanceYieldCursor tag (l3r8YieldCursorAt nameEq actor before)
            ran (Left failure) runExact = landed old (setFiberLifecycle old (Unloading accumulator view (Just failure)))
              ambient LRaiseTag found (rewrite found in rewrite resolveExact in rewrite runExact in Refl) Refl
            ran (Right (localAfter, undo)) runExact = observedTarget rest Refl
              (targetMatches @{nameEq} (targetFiber @{nameEq} @{keyEq} old source) view) Refl
              where
                nextUndo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)
                nextUndo = pushLocalUndo @{keyEq} (componentProvisions component) accumulator undo

                0 observedTarget : (tailSteps : List (StepEffect key value world error
                  (dependencies (componentDependencies component)) (componentProvisions component))) ->
                  (0 restExact : rest = tailSteps) -> (target : Bool) ->
                  targetMatches @{nameEq} (targetFiber @{nameEq} @{keyEq} old source) view = target ->
                  l3r8YieldCursorAt nameEq actor afterState = l3r8AdvanceYieldCursor tag (l3r8YieldCursorAt nameEq actor before)
                observedTarget _ _ False exact = landed old
                  (setFiberRuntime old (localTable localAfter) (Unloading nextUndo view Nothing)) (localWorld localAfter)
                  LDivertTag found (rewrite found in rewrite resolveExact in rewrite runExact in rewrite exact in Refl) Refl
                observedTarget [] restExact True exact = landed old
                  (setFiberRuntime old (localTable localAfter) (Active nextUndo view)) (localWorld localAfter)
                  LFinishTag found (rewrite found in rewrite resolveExact in rewrite runExact in rewrite exact in rewrite restExact in Refl) Refl
                observedTarget (next :: tailSteps) restExact True exact = landed old
                  (setFiberRuntime old (localTable localAfter) (Reloading (next :: tailSteps) nextUndo view)) (localWorld localAfter)
                  LIterTag found (rewrite found in rewrite resolveExact in rewrite runExact in rewrite exact in rewrite restExact in Refl)
                  (cong (\remaining => Just (map registrationYieldTag (componentProgram component), map registrationYieldTag remaining)) (sym restExact))
