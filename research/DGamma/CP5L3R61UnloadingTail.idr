module DGamma.CP5L3R61UnloadingTail

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48ClassifyInstalledAction
import DGamma.CP5L3R48InstalledAction
import DGamma.CP5L3R48UnloadingHop
import DGamma.CP5L3R51OccursAfterAppend
import DGamma.CP5L3R56ComposePath
import DGamma.CP5L3R56ForeignPath
import DGamma.CP5L3R56FramePath
import DGamma.CP5L3R58AdvanceSplit
import DGamma.Metatheory
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow the real continuously-installed suffix of an Unloading row.
||| No further successful head is consumed. Retire only changes the bit;
||| preserve the literal inverse, view and failure payload to the close.
public export
0 l3r61UnloadingTail :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, cut, terminal, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {inside : Transitions cut terminal} -> (prior : Transitions first cut) -> (afterClose : Transitions terminal last) ->
  (0 split : appendTransitions prior (appendTransitions inside afterClose) = whole) ->
  InstalledTrace name key world error value nameEq keyEq actor inside ->
  (component : Component key value world error) -> (parent : Parent name) -> (bit : Bool) ->
  (table : OwnedTable key value (componentProvisions component)) ->
  (undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
  (view : View name (dependencies (componentDependencies component))) -> (outcome : Maybe error) ->
  (0 found : lookupFiber @{nameEq} actor (registry cut) = Just (MkFiber component parent bit table (Unloading undo view outcome))) ->
  (endBit : Bool **
    (lookupFiber @{nameEq} actor (registry terminal) = Just (MkFiber component parent endBit table (Unloading undo view outcome)),
     L3R56ForeignPath keyEq actor whole (projectEffectState @{nameEq} cut) (projectEffectState @{nameEq} terminal)))
l3r61UnloadingTail _ _ _ _ _ _ (InstalledEnd _) _ _ bit _ _ _ _ found = (bit ** (found, L3R56Stay))
l3r61UnloadingTail {name} {key} {world} {error} {value} nameEq keyEq actor {cut} {terminal} {whole}
    prior afterClose split (InstalledStep {middle} action tag checked rest source later) component parent bit table undo view outcome found =
  case l3r48UnloadingHop nameEq keyEq actor cut middle action tag checked source (installedTraceStart later)
      component parent bit table undo view outcome found of
    (nextBit ** nextFound) =>
      case l3r61UnloadingTail nameEq keyEq actor (appendTransitions prior (MoreTransitions (Fired nameEq keyEq action tag checked) NoTransitions))
          afterClose (l3r58AdvanceSplit prior (Fired nameEq keyEq action tag checked) (appendTransitions rest afterClose) split)
          later component parent nextBit table undo view outcome nextFound of
        (endBit ** (endFound, tail)) => (endBit ** (endFound, l3r56ComposePath headPath tail))
  where
    0 occurrence : OccursIn (Fired {before = cut} {afterState = middle} nameEq keyEq action tag checked) whole
    occurrence = replace {p = OccursIn (Fired {before = cut} {afterState = middle} nameEq keyEq action tag checked)} split
      (l3r51OccursAfterAppend prior (MoreTransitions (Fired nameEq keyEq action tag checked) (appendTransitions rest afterClose)) OccursHere)

    0 refuse : (own : Action name key value world error) ->
      applyAction @{nameEq} @{keyEq} own cut = Nothing ->
      checkedApplyAction @{nameEq} @{keyEq} own cut = Just (tag, middle) -> Void
    refuse own absent actual = nothingIsNotJust (trans (sym absent) (checkedActionProjects nameEq keyEq own cut middle tag actual))

    0 role : (actual : Action name key value world error) ->
      checkedApplyAction @{nameEq} @{keyEq} actual cut = Just (tag, middle) ->
      L3R48InstalledAction actor actual -> Either (Not (actor = actionOwner actual)) (actual = ORetire actor)
    role _ _ (L3R48Foreign apart) = Left apart
    role _ _ L3R48Retire = Right Refl
    role _ paid L3R48Advance = void (refuse (LAdvance actor) (rewrite found in Refl) paid)
    role _ paid L3R48Divert = void (refuse (LDivert actor) (rewrite found in Refl) paid)
    role _ paid L3R48Leave = void (refuse (LLeave actor) (rewrite found in Refl) paid)

    0 headPath : L3R56ForeignPath keyEq actor whole (projectEffectState @{nameEq} cut) (projectEffectState @{nameEq} middle)
    headPath = l3r56FramePath nameEq keyEq actor (Fired nameEq keyEq action tag checked) occurrence
      (role action checked (l3r48ClassifyInstalledAction nameEq keyEq actor cut middle action tag checked source (installedTraceStart later)))
