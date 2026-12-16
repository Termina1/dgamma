module DGamma.L2R71NativeFinishPlan

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.L2R18LifecycleShapes
import DGamma.L2R71FinishPlan

%default total
%unbound_implicits off

||| Invert an actual checked LAdvance tagged Finish from the installed row.
||| Observe the capability, callback, target match and continuation in the
||| same order as the evaluator. Failure or a different rule cannot be Finish.
export
0 nativeFinishPlan : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> (ambient : world) ->
  (cells : Registry name key value world error) -> (row : Fiber name key value world error) ->
  (after : SystemState name key value world error) ->
  (0 found : lookupFiber @{ne} actor cells = Just row) ->
  (0 checked : checkedApplyAction @{ne} @{ke} (LAdvance actor) (MkSystemState ambient cells) = Just (LFinishTag, after)) ->
  FinishPlan ne ke actor ambient cells row after
nativeFinishPlan {name} {key} {world} {error} {value} ne ke actor ambient cells (MkFiber comp home flag table (Inactive outcome)) after found checked =
  case trans (sym absent) (checkedActionProjects ne ke (LAdvance actor) (MkSystemState ambient cells) after LFinishTag checked) of
    Refl impossible
  where
    0 absent : applyAction @{ne} @{ke} {name} {key} {world} {error} {value} (LAdvance actor) (MkSystemState ambient cells) = Nothing
    absent = rewrite found in Refl
nativeFinishPlan {name} {key} {world} {error} {value} ne ke actor ambient cells (MkFiber comp home flag table (Active acc view)) after found checked =
  case trans (sym absent) (checkedActionProjects ne ke (LAdvance actor) (MkSystemState ambient cells) after LFinishTag checked) of
    Refl impossible
  where
    0 absent : applyAction @{ne} @{ke} {name} {key} {world} {error} {value} (LAdvance actor) (MkSystemState ambient cells) = Nothing
    absent = rewrite found in Refl
nativeFinishPlan {name} {key} {world} {error} {value} ne ke actor ambient cells (MkFiber comp home flag table (Unloading acc view outcome)) after found checked =
  case trans (sym absent) (checkedActionProjects ne ke (LAdvance actor) (MkSystemState ambient cells) after LFinishTag checked) of
    Refl impossible
  where
    0 absent : applyAction @{ne} @{ke} {name} {key} {world} {error} {value} (LAdvance actor) (MkSystemState ambient cells) = Nothing
    absent = rewrite found in Refl
nativeFinishPlan {name} {key} {world} {error} {value} ne ke actor ambient cells (MkFiber comp home flag table (Reloading [] acc view)) after found checked =
  observe (targetMatches @{ne} (targetFiber @{ne} @{ke} {name} {key} {world} {error} {value}
    (MkFiber comp home flag table (Reloading [] acc view)) cells) view) Refl
  where
    0 raw : applyAction @{ne} @{ke} {name} {key} {world} {error} {value} (LAdvance actor) (MkSystemState ambient cells) = Just (LFinishTag, after)
    raw = checkedActionProjects ne ke (LAdvance actor) (MkSystemState ambient cells) after LFinishTag checked

    0 observe : (seen : Bool) ->
      (0 exact : targetMatches @{ne} (targetFiber @{ne} @{ke} {name} {key} {world} {error} {value}
        (MkFiber comp home flag table (Reloading [] acc view)) cells) view = seen) ->
      FinishPlan ne ke actor ambient cells (MkFiber comp home flag table (Reloading [] acc view)) after
    observe True exact = EmptyFinishPlan view exact (cong snd (justInjective (trans (sym raw)
      (nativeEmptyFinishRawAtFound ne ke actor (MkSystemState ambient cells)
        (MkFiber comp home flag table (Reloading [] acc view)) acc view found Refl exact))))
    observe False exact = case cong fst (justInjective (trans (sym raw) diverted)) of
      Refl impossible
      where
        0 diverted : applyAction @{ne} @{ke} {name} {key} {world} {error} {value} (LAdvance actor) (MkSystemState ambient cells) = Just (LDivertTag,
          MkSystemState ambient (replaceBinding @{ne} actor (MkFiber comp home flag table (Unloading acc view Nothing)) cells))
        diverted = rewrite found in rewrite exact in Refl
nativeFinishPlan {name} {key} {world} {error} {value} ne ke actor ambient cells
    (MkFiber comp home flag table (Reloading (step :: rest) acc view)) after found checked =
  readCapability (resolveCommittedValues @{ne} @{ke} {name} {key} {world} {error} {value}
    (dependencies (componentDependencies comp)) view cells) Refl
  where
    St : Type
    St = SystemState name key value world error

    Local : Type
    Local = LocalState key value world (componentProvisions comp)

    Capability : Type
    Capability = DepValues key value (dependencies (componentDependencies comp))

    Effect : Type
    Effect = StepEffect key value world error (dependencies (componentDependencies comp)) (componentProvisions comp)

    0 raw : applyAction @{ne} @{ke} {name} {key} {world} {error} {value} (LAdvance actor) (MkSystemState ambient cells) = Just (LFinishTag, after)
    raw = checkedActionProjects ne ke (LAdvance actor) (MkSystemState ambient cells) after LFinishTag checked

    0 readRest : (seen : List Effect) -> (0 terminal : rest = seen) ->
      (capability : Capability) -> (result : Local) -> (undo : Local -> Local) ->
      (0 resolved : resolveCommittedValues @{ne} @{ke} {name} {key} {world} {error} {value}
        (dependencies (componentDependencies comp)) view cells = Just capability) ->
      (0 ran : runStepEffect step capability
        (MkLocalState ambient (restrictOwnedPreservingOrder @{ke} (componentProvisions comp) (ownedValues table))) = Right (result, undo)) ->
      (0 matched : targetMatches @{ne} (targetFiber @{ne} @{ke} {name} {key} {world} {error} {value}
        (MkFiber comp home flag table (Reloading (step :: rest) acc view)) cells) view = True) ->
      FinishPlan ne ke actor ambient cells (MkFiber comp home flag table (Reloading (step :: rest) acc view)) after
    readRest [] terminal capability result undo resolved ran matched =
      replace {p = \tail => FinishPlan ne ke actor ambient cells (MkFiber comp home flag table (Reloading (step :: tail) acc view)) after}
        (sym terminal) (EffectFinishPlan step view capability result undo resolved ran matchedOne
          (cong snd (justInjective (trans (sym raw) finished))))
      where
        0 matchedOne : targetMatches @{ne} (targetFiber @{ne} @{ke} {name} {key} {world} {error} {value}
          (MkFiber comp home flag table (Reloading [step] acc view)) cells) view = True
        matchedOne = replace {p = \tail => targetMatches @{ne} (targetFiber @{ne} @{ke} {name} {key} {world} {error} {value}
          (MkFiber comp home flag table (Reloading (step :: tail) acc view)) cells) view = True} terminal matched

        0 finished : applyAction @{ne} @{ke} {name} {key} {world} {error} {value} (LAdvance actor) (MkSystemState ambient cells) = Just (LFinishTag,
          MkSystemState (localWorld result) (replaceBinding @{ne} actor
            (MkFiber comp home flag (localTable result) (Active (pushLocalUndo @{ke} (componentProvisions comp) acc undo) view)) cells))
        finished = rewrite found in rewrite resolved in rewrite ran in rewrite matched in rewrite terminal in Refl
    readRest (next :: later) terminal capability result undo resolved ran matched =
      case cong fst (justInjective (trans (sym raw) iterated)) of Refl impossible
      where
        0 iterated : applyAction @{ne} @{ke} {name} {key} {world} {error} {value} (LAdvance actor) (MkSystemState ambient cells) = Just (LIterTag,
          MkSystemState (localWorld result) (replaceBinding @{ne} actor (MkFiber comp home flag (localTable result)
            (Reloading (next :: later) (pushLocalUndo @{ke} (componentProvisions comp) acc undo) view)) cells))
        iterated = rewrite found in rewrite resolved in rewrite ran in rewrite matched in rewrite terminal in Refl

    0 readMatch : (seen : Bool) ->
      (0 matched : targetMatches @{ne} (targetFiber @{ne} @{ke} {name} {key} {world} {error} {value}
        (MkFiber comp home flag table (Reloading (step :: rest) acc view)) cells) view = seen) ->
      (capability : Capability) -> (result : Local) -> (undo : Local -> Local) ->
      (0 resolved : resolveCommittedValues @{ne} @{ke} {name} {key} {world} {error} {value}
        (dependencies (componentDependencies comp)) view cells = Just capability) ->
      (0 ran : runStepEffect step capability
        (MkLocalState ambient (restrictOwnedPreservingOrder @{ke} (componentProvisions comp) (ownedValues table))) = Right (result, undo)) ->
      FinishPlan ne ke actor ambient cells (MkFiber comp home flag table (Reloading (step :: rest) acc view)) after
    readMatch True matched capability result undo resolved ran = readRest rest Refl capability result undo resolved ran matched
    readMatch False matched capability result undo resolved ran =
      case cong fst (justInjective (trans (sym raw) diverted)) of Refl impossible
      where
        0 diverted : applyAction @{ne} @{ke} {name} {key} {world} {error} {value} (LAdvance actor) (MkSystemState ambient cells) = Just (LDivertTag,
          MkSystemState (localWorld result) (replaceBinding @{ne} actor (MkFiber comp home flag (localTable result)
            (Unloading (pushLocalUndo @{ke} (componentProvisions comp) acc undo) view Nothing)) cells))
        diverted = rewrite found in rewrite resolved in rewrite ran in rewrite matched in Refl

    0 readCallback : (capability : Capability) -> (seen : Either error (Local, Local -> Local)) ->
      (0 resolved : resolveCommittedValues @{ne} @{ke} {name} {key} {world} {error} {value}
        (dependencies (componentDependencies comp)) view cells = Just capability) ->
      (0 ran : runStepEffect step capability
        (MkLocalState ambient (restrictOwnedPreservingOrder @{ke} (componentProvisions comp) (ownedValues table))) = seen) ->
      FinishPlan ne ke actor ambient cells (MkFiber comp home flag table (Reloading (step :: rest) acc view)) after
    readCallback capability (Left err) resolved ran =
      case cong fst (justInjective (trans (sym raw) raised)) of Refl impossible
      where
        0 raised : applyAction @{ne} @{ke} {name} {key} {world} {error} {value} (LAdvance actor) (MkSystemState ambient cells) = Just (LRaiseTag,
          MkSystemState ambient (replaceBinding @{ne} actor (MkFiber comp home flag table (Unloading acc view (Just err))) cells))
        raised = rewrite found in rewrite resolved in rewrite ran in Refl
    readCallback capability (Right (result, undo)) resolved ran = readMatch
      (targetMatches @{ne} (targetFiber @{ne} @{ke} {name} {key} {world} {error} {value} (MkFiber comp home flag table (Reloading (step :: rest) acc view)) cells) view)
      Refl capability result undo resolved ran

    0 readCapability : (seen : Maybe Capability) ->
      (0 resolved : resolveCommittedValues @{ne} @{ke} {name} {key} {world} {error} {value}
        (dependencies (componentDependencies comp)) view cells = seen) ->
      FinishPlan ne ke actor ambient cells (MkFiber comp home flag table (Reloading (step :: rest) acc view)) after
    readCapability Nothing resolved = case trans (sym absent) raw of Refl impossible
      where
        0 absent : applyAction @{ne} @{ke} {name} {key} {world} {error} {value} (LAdvance actor) (MkSystemState ambient cells) = Nothing
        absent = rewrite found in rewrite resolved in Refl
    readCapability (Just capability) resolved = readCallback capability
      (runStepEffect step capability (MkLocalState ambient
        (restrictOwnedPreservingOrder @{ke} (componentProvisions comp) (ownedValues table)))) resolved Refl
