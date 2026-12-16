module DGamma.CP5L3R63MatchedAtSplit

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R62Inventory
import DGamma.CP5L3R62MatchedInventory
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Integrate an actual matched success at the original's literal split.
||| The occurrence is constructed here, not supplied by the caller.
public export
0 l3r63MatchedAtSplit :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, before, afterState, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (physical : Transitions first before) -> {letters : List (L3R61Forward whole)} ->
  (tag : RuleTag) -> (0 checked : checkedApplyAction @{nameEq} @{keyEq} (LAdvance actor) before = Just (tag, afterState)) ->
  (remaining : Transitions afterState last) ->
  (0 split : appendTransitions physical (MoreTransitions (Fired nameEq keyEq (LAdvance actor) tag checked) remaining) = whole) ->
  {component : Component key value world error} -> {view : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  L3R48NativeYield nameEq keyEq actor {before} {afterState} (Fired {before} {afterState} nameEq keyEq (LAdvance actor) tag checked) component view step rest undo ->
  L3R62Inventory nameEq keyEq whole physical letters ->
  (nextWord : List (L3R61Forward whole) ** L3R62Inventory nameEq keyEq whole
    (appendTransitions physical (MoreTransitions (Fired nameEq keyEq (LAdvance actor) tag checked) NoTransitions)) nextWord)
l3r63MatchedAtSplit nameEq keyEq actor {before} {afterState} {whole} physical tag checked remaining split native previous =
  case l3r62MatchedInventory nameEq keyEq actor
      (MkLocatedActionOccurrence before afterState physical (Fired nameEq keyEq (LAdvance actor) tag checked) remaining Refl split)
      native previous of
    (_ ** advanced) => (_ ** advanced)
