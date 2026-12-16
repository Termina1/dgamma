module DGamma.CP5L3R48ReadNonemptyAdvance

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R48AdvanceRead
import DGamma.CP5L3R48ReadMatchedYield
import DGamma.CP5L3R48StageYield
import DGamma.Metatheory
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow actual committed capability, callback result and (only after
||| success) target guard. Both abnormal tags enter Unloading in the real
||| destination, including Divert after a successful callback.
public export
0 l3r48ReadNonemptyAdvance :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  (ambient : world) -> (source : Registry name key value world error) ->
  (afterState : SystemState name key value world error) -> (tag : RuleTag) ->
  (component : Component key value world error) -> (parent : Parent name) -> (bit : Bool) ->
  (table : OwnedTable key value (componentProvisions component)) ->
  (accum : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
  (view : View name (dependencies (componentDependencies component))) ->
  (step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)) ->
  (rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))) ->
  lookupFiber @{nameEq} actor source = Just (MkFiber component parent bit table (Reloading (step :: rest) accum view)) ->
  applyAction @{nameEq} @{keyEq} (LAdvance actor) (MkSystemState ambient source) = Just (tag, afterState) ->
  L3R48AdvanceRead nameEq keyEq actor (MkSystemState ambient source) afterState component parent bit table accum view (step :: rest) tag
l3r48ReadNonemptyAdvance {name} {key} {world} {error} {value}
    nameEq keyEq actor ambient source afterState tag component parent bit table accum view step rest found raw =
  seeCapability (resolveCommittedValues {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
    (dependencies (componentDependencies component)) view source) Refl
  where
    0 seeGuard : (yielded : L3R48StageYield nameEq keyEq (MkSystemState ambient source) component table view step) ->
      (observed : Bool) -> targetMatches @{nameEq} (targetFiber @{nameEq} @{keyEq}
        (MkFiber component parent bit table (Reloading (step :: rest) accum view)) source) view = observed ->
      L3R48AdvanceRead nameEq keyEq actor (MkSystemState ambient source) afterState component parent bit table accum view (step :: rest) tag
    seeGuard yielded True matches = l3r48ReadMatchedYield nameEq keyEq actor ambient source afterState tag
      component parent bit table accum view step rest yielded found matches raw
    seeGuard yielded False misses =
      case justInjective (trans (sym (the
          (applyAction @{nameEq} @{keyEq} (LAdvance actor) (MkSystemState ambient source) =
            Just (LDivertTag, MkSystemState (localWorld (stageAfter yielded)) (replaceBinding @{nameEq} actor
              (MkFiber component parent bit (localTable (stageAfter yielded))
                (Unloading (pushLocalUndo @{keyEq} (componentProvisions component) accum (stageInverse yielded)) view Nothing)) source)))
          (rewrite found in rewrite stageCapabilityRead yielded in rewrite stageRan yielded in rewrite misses in Refl))) raw) of
        Refl => MkL3R48AdvanceRead (Left (Right Refl,
          rewrite lookupReplacedFiber @{nameEq} actor (MkFiber component parent bit table (Reloading (step :: rest) accum view))
            (MkFiber component parent bit (localTable (stageAfter yielded))
              (Unloading (pushLocalUndo @{keyEq} (componentProvisions component) accum (stageInverse yielded)) view Nothing)) source found in Refl))
    0 seeRun : (capability : DepValues key value (dependencies (componentDependencies component))) ->
      resolveCommittedValues {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
        (dependencies (componentDependencies component)) view source = Just capability ->
      (observed : Either error (LocalState key value world (componentProvisions component),
        LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component))) ->
      runStepEffect step capability
        (MkLocalState ambient (restrictOwnedPreservingOrder @{keyEq} (componentProvisions component) (ownedValues table))) = observed ->
      L3R48AdvanceRead nameEq keyEq actor (MkSystemState ambient source) afterState component parent bit table accum view (step :: rest) tag
    seeRun capability resolved (Left failure) ran =
      case justInjective (trans (sym (the
          (applyAction @{nameEq} @{keyEq} (LAdvance actor) (MkSystemState ambient source) =
            Just (LRaiseTag, MkSystemState ambient (replaceBinding @{nameEq} actor
              (MkFiber component parent bit table (Unloading accum view (Just failure))) source)))
          (rewrite found in rewrite resolved in rewrite ran in Refl))) raw) of
        Refl => MkL3R48AdvanceRead (Left (Left Refl,
          rewrite lookupReplacedFiber @{nameEq} actor (MkFiber component parent bit table (Reloading (step :: rest) accum view))
            (MkFiber component parent bit table (Unloading accum view (Just failure))) source found in Refl))
    seeRun capability resolved (Right (localAfter, undo)) ran =
      seeGuard (MkL3R48StageYield capability localAfter undo resolved ran)
        (targetMatches @{nameEq} (targetFiber @{nameEq} @{keyEq}
          (MkFiber component parent bit table (Reloading (step :: rest) accum view)) source) view) Refl
    0 seeCapability : (observed : Maybe (DepValues key value (dependencies (componentDependencies component)))) ->
      resolveCommittedValues {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
        (dependencies (componentDependencies component)) view source = observed ->
      L3R48AdvanceRead nameEq keyEq actor (MkSystemState ambient source) afterState component parent bit table accum view (step :: rest) tag
    seeCapability Nothing missing = void (nothingIsNotJust (trans (sym (the
      (applyAction @{nameEq} @{keyEq} (LAdvance actor) (MkSystemState ambient source) = Nothing)
      (rewrite found in rewrite missing in Refl))) raw))
    seeCapability (Just capability) resolved = seeRun capability resolved
      (runStepEffect step capability
        (MkLocalState ambient (restrictOwnedPreservingOrder @{keyEq} (componentProvisions component) (ownedValues table)))) Refl
