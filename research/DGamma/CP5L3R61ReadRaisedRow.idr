module DGamma.CP5L3R61ReadRaisedRow

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R48StageYield
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the actual LRaise payload and unchanged prior accumulator. A
||| physically successful nonempty callback cannot be this branch.
public export
0 l3r61ReadRaisedRow :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  (before, afterState : SystemState name key value world error) ->
  (component : Component key value world error) -> (parent : Parent name) -> (bit : Bool) ->
  (table : OwnedTable key value (componentProvisions component)) ->
  (priorUndo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
  (view : View name (dependencies (componentDependencies component))) ->
  (step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)) ->
  (rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))) ->
  (0 found : lookupFiber @{nameEq} actor (registry before) = Just (MkFiber component parent bit table (Reloading (step :: rest) priorUndo view))) ->
  (0 checked : checkedApplyAction @{nameEq} @{keyEq} (LAdvance actor) before = Just (LRaiseTag, afterState)) ->
  (failure : error ** lookupFiber @{nameEq} actor (registry afterState) =
    Just (MkFiber component parent bit table (Unloading priorUndo view (Just failure))))
l3r61ReadRaisedRow {name} {key} {world} {error} {value} nameEq keyEq actor
    (MkSystemState ambient source) afterState component parent bit table priorUndo view step rest found checked =
  readCapability (resolveCommittedValues {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
    (dependencies (componentDependencies component)) view source) Refl
  where
    0 rawRead : applyAction @{nameEq} @{keyEq} (LAdvance actor) (MkSystemState ambient source) = Just (LRaiseTag, afterState)
    rawRead = checkedActionProjects nameEq keyEq (LAdvance actor) (MkSystemState ambient source) afterState LRaiseTag checked

    0 tagClash : (seen : Maybe RuleTag) -> Not (seen = Just LRaiseTag) ->
      map fst (applyAction @{nameEq} @{keyEq} (LAdvance actor)
        (the (SystemState name key value world error) (MkSystemState ambient source))) = seen -> Void
    tagClash seen impossibleTag read = impossibleTag (trans (sym read) (cong (map fst) rawRead))

    0 rejectMatched : (yielded : L3R48StageYield nameEq keyEq (MkSystemState ambient source) component table view step) ->
      (observed : Bool) -> targetMatches @{nameEq} (targetFiber @{nameEq} @{keyEq}
        (MkFiber component parent bit table (Reloading (step :: rest) priorUndo view)) source) view = observed ->
      (remaining : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))) ->
      rest = remaining -> Void
    rejectMatched yielded False misses _ _ = tagClash (Just LDivertTag)
      (\notEqual => case notEqual of Refl impossible)
      (rewrite found in rewrite stageCapabilityRead yielded in rewrite stageRan yielded in rewrite misses in Refl)
    rejectMatched yielded True matches [] empty = tagClash (Just LFinishTag)
      (\notEqual => case notEqual of Refl impossible)
      (rewrite found in rewrite stageCapabilityRead yielded in rewrite stageRan yielded in rewrite matches in rewrite empty in Refl)
    rejectMatched yielded True matches (_ :: _) nonempty = tagClash (Just LIterTag)
      (\notEqual => case notEqual of Refl impossible)
      (rewrite found in rewrite stageCapabilityRead yielded in rewrite stageRan yielded in rewrite matches in rewrite nonempty in Refl)

    0 readCallback : (capability : DepValues key value (dependencies (componentDependencies component))) ->
      resolveCommittedValues {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
        (dependencies (componentDependencies component)) view source = Just capability ->
      (observed : Either error (LocalState key value world (componentProvisions component),
        LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component))) ->
      runStepEffect step capability (MkLocalState ambient (restrictOwnedPreservingOrder @{keyEq} (componentProvisions component) (ownedValues table))) = observed ->
      (failure : error ** lookupFiber @{nameEq} actor (registry afterState) =
        Just (MkFiber component parent bit table (Unloading priorUndo view (Just failure))))
    readCallback capability resolved (Left failure) ran =
      case justInjective (trans (sym (the
          (applyAction @{nameEq} @{keyEq} (LAdvance actor) (MkSystemState ambient source) =
            Just (LRaiseTag, MkSystemState ambient (replaceBinding @{nameEq} actor
              (MkFiber component parent bit table (Unloading priorUndo view (Just failure))) source)))
          (rewrite found in rewrite resolved in rewrite ran in Refl))) rawRead) of
        Refl => (failure ** lookupReplacedFiber @{nameEq} actor (MkFiber component parent bit table (Reloading (step :: rest) priorUndo view))
          (MkFiber component parent bit table (Unloading priorUndo view (Just failure))) source found)
    readCallback capability resolved (Right (next, undo)) ran =
      void (rejectMatched (MkL3R48StageYield capability next undo resolved ran)
        (targetMatches @{nameEq} (targetFiber @{nameEq} @{keyEq}
          (MkFiber component parent bit table (Reloading (step :: rest) priorUndo view)) source) view) Refl rest Refl)

    0 readCapability : (observed : Maybe (DepValues key value (dependencies (componentDependencies component)))) ->
      resolveCommittedValues {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
        (dependencies (componentDependencies component)) view source = observed ->
      (failure : error ** lookupFiber @{nameEq} actor (registry afterState) =
        Just (MkFiber component parent bit table (Unloading priorUndo view (Just failure))))
    readCapability Nothing missing = void (tagClash Nothing nothingIsNotJust (rewrite found in rewrite missing in Refl))
    readCapability (Just capability) resolved = readCallback capability resolved
      (runStepEffect step capability (MkLocalState ambient (restrictOwnedPreservingOrder @{keyEq}
        (componentProvisions component) (ownedValues table)))) Refl
