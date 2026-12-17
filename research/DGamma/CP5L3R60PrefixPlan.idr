module DGamma.CP5L3R60PrefixPlan

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R60CapturedBlock
import DGamma.CP5L3R60EpisodeOrigin
import DGamma.CP5L3R60Forward
import DGamma.CP5L3R60NeutralCheck
import DGamma.CP5L3R60Partition
import DGamma.CP5L3R60Unload
import DGamma.Metatheory
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

parameters {name, key, world, error : Type} {value : key -> Type}
           (nameEq : DecEq name) (keyEq : DecEq key)
           {first, last : SystemState name key value world error} (whole : Transitions first last)
  ||| A physical-prefix inventory on the supported alphabet. Every physical
  ||| edge is accounted for: a classified neutral frame, a stamped native
  ||| forward, or a real close removing the exact actor subword. No index
  ||| contains an Unload. A general producer of this evidence is not asserted.
  public export
  data L3R60PrefixPlan :
    {cut : SystemState name key value world error} -> Transitions first cut ->
    List (L3R60Forward whole) -> Type where
    L3R60PrefixStart : L3R60PrefixPlan (NoTransitions {state = first}) []
    L3R60PrefixFrame :
      {before, afterState : SystemState name key value world error} ->
      {physical : Transitions first before} -> {letters : List (L3R60Forward whole)} ->
      (edge : Transition before afterState) -> (0 remaining : Transitions afterState last) ->
      (0 split : appendTransitions physical (MoreTransitions edge remaining) = whole) ->
      (0 neutral : l3r60NeutralCheck edge = True) ->
      (0 frame : EffectStateRelated keyEq (projectEffectState @{nameEq} before) (projectEffectState @{nameEq} afterState)) ->
      L3R60PrefixPlan physical letters ->
      L3R60PrefixPlan (appendTransitions physical (MoreTransitions edge NoTransitions)) letters
    L3R60PrefixAdvance :
      {letters : List (L3R60Forward whole)} -> (letter : L3R60Forward whole) ->
      L3R60PrefixPlan (beforeActionOccurrence (atYieldOccurrence (forwardYield letter))) letters ->
      L3R60PrefixPlan (appendTransitions (beforeActionOccurrence (atYieldOccurrence (forwardYield letter)))
        (MoreTransitions (locatedTransition (atYieldOccurrence (forwardYield letter))) NoTransitions)) (letters ++ [letter])
    L3R60PrefixClose :
      {letters, selected, complement : List (L3R60Forward whole)} -> (closing : L3R60Unload whole) ->
      (0 sameNameEq : unloadNameEq closing = nameEq) -> (0 sameKeyEq : unloadKeyEq closing = keyEq) ->
      {component : Component key value world error} -> {parent : Parent name} -> {bit : Bool} ->
      {table : OwnedTable key value (componentProvisions component)} ->
      {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
      {view : View name (dependencies (componentDependencies component))} -> {outcome : Maybe error} ->
      L3R60Partition (unloadActor closing) letters selected complement ->
      L3R60CapturedBlock (unloadNameEq closing) (unloadKeyEq closing) (unloadActor closing) whole
        (locatedActionOrdinal (episodeBegin (unloadEpisode closing))) component (actionBeforeState (unloadAt closing))
        (actionAfterState (episodeBegin (unloadEpisode closing))) (\input => input) undo selected ->
      (0 found : lookupFiber @{unloadNameEq closing} (unloadActor closing) (registry (actionBeforeState (unloadAt closing))) =
        Just (MkFiber component parent bit table (Unloading undo view outcome))) ->
      L3R60PrefixPlan (beforeActionOccurrence (unloadAt closing)) letters ->
      L3R60PrefixPlan (appendTransitions (beforeActionOccurrence (unloadAt closing))
        (MoreTransitions (locatedTransition (unloadAt closing)) NoTransitions)) complement
