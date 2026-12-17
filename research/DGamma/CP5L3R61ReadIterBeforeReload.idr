module DGamma.CP5L3R61ReadIterBeforeReload

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R48AdvanceRead
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48ReadCheckedAdvance
import DGamma.CP5L3R48StageYield
import DGamma.CP5L3R61NoActiveBeforeReload
import DGamma.CP5L3R61NoUnloadingBeforeReload
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| An actual earlier own Advance in the continuously installed prefix to
||| a later real Reloading cut must be an Iter. In particular this lemma is
||| used strictly before, never at, a successful terminal landing.
public export
0 l3r61ReadIterBeforeReload :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {before, afterState, cut : SystemState name key value world error} -> {tail : Transitions afterState cut} ->
  (tag : RuleTag) -> (0 checked : checkedApplyAction @{nameEq} @{keyEq} (LAdvance actor) before = Just (tag, afterState)) ->
  InstalledTrace name key world error value nameEq keyEq actor tail ->
  (0 reloads : reloadingAt @{nameEq} actor cut = True) ->
  (component : Component key value world error) -> (parent : Parent name) -> (bit : Bool) ->
  (table : OwnedTable key value (componentProvisions component)) ->
  (undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
  (view : View name (dependencies (componentDependencies component))) ->
  (remaining : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))) ->
  (0 found : lookupFiber @{nameEq} actor (registry before) = Just (MkFiber component parent bit table (Reloading remaining undo view))) ->
  (step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component) **
   rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)) **
   native : L3R48NativeYield nameEq keyEq actor (Fired {before} {afterState} nameEq keyEq (LAdvance actor) tag checked) component view step rest undo **
    (remaining = step :: rest, tag = LIterTag,
     lookupFiber @{nameEq} actor (registry afterState) = Just (MkFiber component parent bit (localTable (stageAfter (nativeEvaluation native)))
       (Reloading rest (pushLocalUndo @{keyEq} (componentProvisions component) undo (stageInverse (nativeEvaluation native))) view))))
l3r61ReadIterBeforeReload nameEq keyEq actor {before} {afterState} tag checked installed reloads component parent bit table undo view remaining found =
  case advanceRead (l3r48ReadCheckedAdvance nameEq keyEq actor before afterState tag component parent bit table undo view remaining found checked) of
    Left (_, unloads) => void (l3r61NoUnloadingBeforeReload nameEq keyEq actor installed reloads unloads)
    Right (Left (_, _, active)) => void (l3r61NoActiveBeforeReload nameEq keyEq actor installed component parent bit table undo view active reloads)
    Right (Right (step ** rest ** yielded ** (Refl, Left (_, _, active)))) =>
      void (l3r61NoActiveBeforeReload nameEq keyEq actor installed component parent bit (localTable (stageAfter yielded))
        (pushLocalUndo @{keyEq} (componentProvisions component) undo (stageInverse yielded)) view active reloads)
    Right (Right (step ** rest ** yielded ** (Refl, Right iter@(_ ** _ ** (_, rule, resumes))))) =>
      (step ** rest ** MkL3R48NativeYield parent bit table tag checked Refl found yielded (Right iter) ** (Refl, rule, resumes))
