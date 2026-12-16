module DGamma.CP5L3R60ReadLandingAdvance

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R48StageYield
import DGamma.CP5L3R60LandingCapture
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Interpret the actual checked tag at a nonempty native Reloading row.
||| A missing capability cannot step, Left gives Raise, and a matching target
||| gives Iter/Finish. Only real Right plus a missed target yields this packet.
public export
0 l3r60ReadLandingAdvance :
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
  (0 checked : checkedApplyAction @{nameEq} @{keyEq} (LAdvance actor) before = Just (LDivertTag, afterState)) ->
  L3R60LandingCapture nameEq keyEq actor before afterState component parent bit table priorUndo view step rest
l3r60ReadLandingAdvance {name} {key} {world} {error} {value} nameEq keyEq actor
    (MkSystemState ambient source) afterState component parent bit table priorUndo view step rest found checked =
  readCapability (resolveCommittedValues {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
    (dependencies (componentDependencies component)) view source) Refl
  where
    0 rawRead : applyAction @{nameEq} @{keyEq} (LAdvance actor) (MkSystemState ambient source) = Just (LDivertTag, afterState)
    rawRead = checkedActionProjects nameEq keyEq (LAdvance actor) (MkSystemState ambient source) afterState LDivertTag checked

    0 tagClash : (seen : Maybe RuleTag) -> Not (seen = Just LDivertTag) ->
      map fst (applyAction @{nameEq} @{keyEq} (LAdvance actor)
        (the (SystemState name key value world error) (MkSystemState ambient source))) = seen -> Void
    tagClash seen impossibleTag read = impossibleTag (trans (sym read) (cong (map fst) rawRead))

    0 rejectMatched : (yielded : L3R48StageYield nameEq keyEq (MkSystemState ambient source) component table view step) ->
      targetMatches @{nameEq} (targetFiber @{nameEq} @{keyEq}
        (MkFiber component parent bit table (Reloading (step :: rest) priorUndo view)) source) view = True ->
      (remaining : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))) ->
      rest = remaining -> Void
    rejectMatched yielded matches [] empty = tagClash (Just LFinishTag)
      (\notEqual => case notEqual of Refl impossible)
      (rewrite found in rewrite stageCapabilityRead yielded in rewrite stageRan yielded in rewrite matches in rewrite empty in Refl)
    rejectMatched yielded matches (_ :: _) nonempty = tagClash (Just LIterTag)
      (\notEqual => case notEqual of Refl impossible)
      (rewrite found in rewrite stageCapabilityRead yielded in rewrite stageRan yielded in rewrite matches in rewrite nonempty in Refl)

    0 readGuard : (yielded : L3R48StageYield nameEq keyEq (MkSystemState ambient source) component table view step) ->
      (observed : Bool) -> targetMatches @{nameEq} (targetFiber @{nameEq} @{keyEq}
        (MkFiber component parent bit table (Reloading (step :: rest) priorUndo view)) source) view = observed ->
      L3R60LandingCapture nameEq keyEq actor (MkSystemState ambient source) afterState component parent bit table priorUndo view step rest
    readGuard yielded True matches = void (rejectMatched yielded matches rest Refl)
    readGuard yielded False misses =
      case justInjective (trans (sym (the
          (applyAction @{nameEq} @{keyEq} (LAdvance actor) (MkSystemState ambient source) =
            Just (LDivertTag, MkSystemState (localWorld (stageAfter yielded)) (replaceBinding @{nameEq} actor
              (MkFiber component parent bit (localTable (stageAfter yielded))
                (Unloading (pushLocalUndo @{keyEq} (componentProvisions component) priorUndo (stageInverse yielded)) view Nothing)) source)))
          (rewrite found in rewrite stageCapabilityRead yielded in rewrite stageRan yielded in rewrite misses in Refl))) rawRead) of
        Refl => MkL3R60LandingCapture checked found yielded misses
          (lookupReplacedFiber @{nameEq} actor (MkFiber component parent bit table (Reloading (step :: rest) priorUndo view))
            (MkFiber component parent bit (localTable (stageAfter yielded))
              (Unloading (pushLocalUndo @{keyEq} (componentProvisions component) priorUndo (stageInverse yielded)) view Nothing)) source found) Refl

    0 readCallback : (capability : DepValues key value (dependencies (componentDependencies component))) ->
      resolveCommittedValues {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
        (dependencies (componentDependencies component)) view source = Just capability ->
      (observed : Either error (LocalState key value world (componentProvisions component),
        LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component))) ->
      runStepEffect step capability (MkLocalState ambient (restrictOwnedPreservingOrder @{keyEq} (componentProvisions component) (ownedValues table))) = observed ->
      L3R60LandingCapture nameEq keyEq actor (MkSystemState ambient source) afterState component parent bit table priorUndo view step rest
    readCallback capability resolved (Left _) ran = void (tagClash (Just LRaiseTag)
      (\notEqual => case notEqual of Refl impossible)
      (rewrite found in rewrite resolved in rewrite ran in Refl))
    readCallback capability resolved (Right (next, undo)) ran =
      readGuard (MkL3R48StageYield capability next undo resolved ran)
        (targetMatches @{nameEq} (targetFiber @{nameEq} @{keyEq}
          (MkFiber component parent bit table (Reloading (step :: rest) priorUndo view)) source) view) Refl

    0 readCapability : (observed : Maybe (DepValues key value (dependencies (componentDependencies component)))) ->
      resolveCommittedValues {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
        (dependencies (componentDependencies component)) view source = observed ->
      L3R60LandingCapture nameEq keyEq actor (MkSystemState ambient source) afterState component parent bit table priorUndo view step rest
    readCapability Nothing missing = void (tagClash Nothing nothingIsNotJust
      (rewrite found in rewrite missing in Refl))
    readCapability (Just capability) resolved = readCallback capability resolved
      (runStepEffect step capability (MkLocalState ambient (restrictOwnedPreservingOrder @{keyEq}
        (componentProvisions component) (ownedValues table)))) Refl
