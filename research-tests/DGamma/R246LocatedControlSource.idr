module DGamma.R246LocatedControlSource

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect a checked Retire/Remove at its own exact source cut. This does
||| not take a preselected fiber or fabricate a lookup on a different tape.
public export
0 r246LocatedControlSource :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  (controlled : name) -> {action : Action name key value world error} -> O19LocalControl controlled action ->
  (hit : LocatedActionOccurrence action tape) ->
  (fiber : Fiber name key value world error ** lookupFiber @{nameEq} controlled (registry (actionBeforeState hit)) = Just fiber)
r246LocatedControlSource {name} {key} {world} {error} {value} nameEq keyEq aligned controlled control hit =
  o19AlignedControlSourceFiber nameEq keyEq controlled (locatedTransition hit)
    (fst (alignedAppendSplit (MoreTransitions (locatedTransition hit) NoTransitions) (afterActionOccurrence hit)
      (snd (alignedAppendSplit (beforeActionOccurrence hit) (MoreTransitions (locatedTransition hit) (afterActionOccurrence hit))
        (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym (actionOccurrenceDecomposition hit)) aligned)))))
    control (locatedAction hit)
