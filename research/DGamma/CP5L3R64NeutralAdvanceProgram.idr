module DGamma.CP5L3R64NeutralAdvanceProgram

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R48AdvanceRead
import DGamma.CP5L3R48ReadEmptyAdvance
import DGamma.CP5L3R48ReadNonemptyAdvance
import DGamma.CP5L3R60NeutralCheck
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R63AdvanceSource
import DGamma.CP5L3R64ProgramRow
import DGamma.CP5L3R64UnloadingProgram
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| On a checked neutral Advance, empty Finish completes the very same
||| word. Raise or empty Divert can only weaken at the actual Unloading
||| row. A successful matched nonempty head cannot be a neutral edge.
public export
0 l3r64NeutralAdvanceProgram :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (before, afterState : SystemState name key value world error) -> (tag : RuleTag) ->
  (0 checked : checkedApplyAction @{nameEq} @{keyEq} (LAdvance actor) before = Just (tag, afterState)) ->
  (0 neutral : l3r60NeutralCheck (Fired {before} {afterState} nameEq keyEq (LAdvance actor) tag checked) = True) ->
  {selected : List (L3R61Forward whole)} ->
  l3r64ProgramRow nameEq keyEq actor selected (lookupFiber @{nameEq} actor (registry before)) ->
  l3r64ProgramRow nameEq keyEq actor selected (lookupFiber @{nameEq} actor (registry afterState))
l3r64NeutralAdvanceProgram {name} {key} {world} {error} {value} nameEq keyEq actor {whole}
    (MkSystemState ambient rows) afterState tag checked neutral {selected} prior =
  case l3r63AdvanceSource nameEq keyEq actor (MkSystemState ambient rows) afterState tag checked of
    (c ** p ** b ** t ** v ** [] ** u ** found) =>
      case advanceRead (l3r48ReadEmptyAdvance nameEq keyEq actor ambient rows afterState tag c p b t u v found raw) of
        Left (_, unloading) => l3r64UnloadingProgram nameEq keyEq actor afterState unloading
        Right (Left (_, _, active)) => replace {p = l3r64ProgramRow nameEq keyEq actor selected} (sym active)
          (replace {p = l3r64ProgramRow nameEq keyEq actor selected} found prior)
        Right (Right (_ ** _ ** _ ** (empty, _))) => case empty of Refl impossible
    (c ** p ** b ** t ** v ** (step :: rest) ** u ** found) =>
      case advanceRead (l3r48ReadNonemptyAdvance nameEq keyEq actor ambient rows afterState tag c p b t u v step rest found raw) of
        Left (_, unloading) => l3r64UnloadingProgram nameEq keyEq actor afterState unloading
        Right (Left (empty, _, _)) => case empty of Refl impossible
        Right (Right (_ ** _ ** _ ** (_, Left (_, rule, _)))) =>
          void (replace {p = contradictNeutral} (sym rule)
            (\edge, claim => absurd (trans (sym (finishNonempty found edge)) claim)) checked neutral)
        Right (Right (_ ** _ ** _ ** (_, Right (_ ** _ ** (_, rule, _))))) =>
          void (replace {p = contradictNeutral} (sym rule) (\_, claim => absurd claim) checked neutral)
  where
    0 raw : applyAction @{nameEq} @{keyEq} (LAdvance actor) (MkSystemState ambient rows) = Just (tag, afterState)
    raw = checkedActionProjects nameEq keyEq (LAdvance actor) (MkSystemState ambient rows) afterState tag checked

    0 contradictNeutral : RuleTag -> Type
    contradictNeutral seen =
      (0 eq : checkedApplyAction @{nameEq} @{keyEq} (LAdvance actor) (MkSystemState ambient rows) = Just (seen, afterState)) ->
      (0 guard : l3r60NeutralCheck (Fired {before = MkSystemState ambient rows} {afterState} nameEq keyEq (LAdvance actor) seen eq) = True) -> Void

    0 finishNonempty :
      {c : Component key value world error} -> {p : Parent name} -> {b : Bool} ->
      {t : OwnedTable key value (componentProvisions c)} ->
      {u : LocalState key value world (componentProvisions c) -> LocalState key value world (componentProvisions c)} ->
      {v : View name (dependencies (componentDependencies c))} ->
      {head : StepEffect key value world error (dependencies (componentDependencies c)) (componentProvisions c)} ->
      {tail : List (StepEffect key value world error (dependencies (componentDependencies c)) (componentProvisions c))} ->
      (0 found : lookupFiber @{nameEq} actor rows = Just (MkFiber c p b t (Reloading (head :: tail) u v))) ->
      (0 rule : checkedApplyAction @{nameEq} @{keyEq} (LAdvance actor) (MkSystemState ambient rows) = Just (LFinishTag, afterState)) ->
      l3r60NeutralCheck (Fired {before = MkSystemState ambient rows} {afterState} nameEq keyEq (LAdvance actor) LFinishTag rule) = False
    finishNonempty found _ = rewrite found in Refl
