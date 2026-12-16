module DGamma.CP5L3R48ReadMatchedYield

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R48AdvanceRead
import DGamma.CP5L3R48StageYield
import DGamma.Metatheory
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Decode the successful matched branch using both actual evaluator
||| equalities. Its exact pushed accumulator is in the destination lookup.
public export
0 l3r48ReadMatchedYield :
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
  (yielded : L3R48StageYield nameEq keyEq (MkSystemState ambient source) component table view step) ->
  lookupFiber @{nameEq} actor source = Just (MkFiber component parent bit table (Reloading (step :: rest) accum view)) ->
  targetMatches @{nameEq} (targetFiber @{nameEq} @{keyEq}
    (MkFiber component parent bit table (Reloading (step :: rest) accum view)) source) view = True ->
  applyAction @{nameEq} @{keyEq} (LAdvance actor) (MkSystemState ambient source) = Just (tag, afterState) ->
  L3R48AdvanceRead nameEq keyEq actor (MkSystemState ambient source) afterState component parent bit table accum view (step :: rest) tag
l3r48ReadMatchedYield nameEq keyEq actor ambient source afterState tag component parent bit table accum view step [] yielded found matches raw =
  case justInjective (trans (sym (the
      (applyAction @{nameEq} @{keyEq} (LAdvance actor) (MkSystemState ambient source) =
        Just (LFinishTag, MkSystemState (localWorld (stageAfter yielded)) (replaceBinding @{nameEq} actor
          (MkFiber component parent bit (localTable (stageAfter yielded))
            (Active (pushLocalUndo @{keyEq} (componentProvisions component) accum (stageInverse yielded)) view)) source)))
      (rewrite found in rewrite stageCapabilityRead yielded in rewrite stageRan yielded in rewrite matches in Refl))) raw) of
    Refl => MkL3R48AdvanceRead (Right (Right (step ** [] ** yielded ** (Refl, Left (Refl, Refl,
      lookupReplacedFiber @{nameEq} actor (MkFiber component parent bit table (Reloading [step] accum view))
        (MkFiber component parent bit (localTable (stageAfter yielded))
          (Active (pushLocalUndo @{keyEq} (componentProvisions component) accum (stageInverse yielded)) view)) source found)))))
l3r48ReadMatchedYield nameEq keyEq actor ambient source afterState tag component parent bit table accum view step (next :: more) yielded found matches raw =
  case justInjective (trans (sym (the
      (applyAction @{nameEq} @{keyEq} (LAdvance actor) (MkSystemState ambient source) =
        Just (LIterTag, MkSystemState (localWorld (stageAfter yielded)) (replaceBinding @{nameEq} actor
          (MkFiber component parent bit (localTable (stageAfter yielded))
            (Reloading (next :: more) (pushLocalUndo @{keyEq} (componentProvisions component) accum (stageInverse yielded)) view)) source)))
      (rewrite found in rewrite stageCapabilityRead yielded in rewrite stageRan yielded in rewrite matches in Refl))) raw) of
    Refl => MkL3R48AdvanceRead (Right (Right (step ** (next :: more) ** yielded ** (Refl, Right (next ** more ** (Refl, Refl,
      lookupReplacedFiber @{nameEq} actor (MkFiber component parent bit table (Reloading (step :: next :: more) accum view))
        (MkFiber component parent bit (localTable (stageAfter yielded))
          (Reloading (next :: more) (pushLocalUndo @{keyEq} (componentProvisions component) accum (stageInverse yielded)) view)) source found))))))
