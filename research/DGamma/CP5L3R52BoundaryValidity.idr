module DGamma.CP5L3R52BoundaryValidity

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R48OpeningGeneration
import DGamma.CP5L3R48OriginalUndo
import DGamma.CP5L3R48OriginalYieldAtOffset
import DGamma.CP5L3R48ProgramOffset
import DGamma.CP5L3R48StampedYield
import DGamma.CP5L3R51OriginalSpan
import DGamma.CP5L3R51OriginalSpanAtOffset
import DGamma.CP5L3R52BoundaryCommitted
import DGamma.CP5L3R52BoundaryTail
import DGamma.CP5L3R52CommittedValidity
import DGamma.CP5L3R52OpenedAligned
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Validity at the exact computed cut, including the actual committed view.
public export
0 l3r52BoundaryValidity :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last : SystemState name key value world error} -> {tape : Transitions first last} ->
  {component : Component key value world error} -> {parent : Parent name} -> {bit : Bool} ->
  {table : OwnedTable key value (componentProvisions component)} ->
  {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {view : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  {offset : Nat} ->
  (body : L3R48OriginalUndo nameEq keyEq actor tape component parent bit table undo view) ->
  (position : L3R48ProgramOffset (componentProgram component) offset step rest) ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  registryWellFormed @{nameEq} @{keyEq} first = True ->
  ( registryWellFormed @{nameEq} @{keyEq} (originalAnchor (l3r51OriginalSpanAtOffset body position)) = True,
    viewBindingsInvariant @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
      (dependencies (componentDependencies component)) view (registry (originalAnchor (l3r51OriginalSpanAtOffset body position))) = True )
l3r52BoundaryValidity {name} {key} {world} {error} {value} {nameEq} {keyEq} {actor} {component} {view} body position aligned valid =
  case l3r52OpenedAligned nameEq keyEq (nativeOpening body) aligned valid of
    (suffixAligned, openedValid) =>
      case l3r52BoundaryTail (nativeOpening body) (atYieldOccurrence (stampedYield (l3r48OriginalYieldAtOffset body position)))
        (l3r51OriginalSpanAtOffset body position) of
          (following ** split) => case alignedAppendSplit (fromActualOpening (l3r51OriginalSpanAtOffset body position)) following
            (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym split) suffixAligned) of
              (priorAligned, _) => consume
                (alignedTraceWellFormedEnd nameEq keyEq (fromActualOpening (l3r51OriginalSpanAtOffset body position)) priorAligned openedValid)
  where
    0 consume : (cutValid : registryWellFormed @{nameEq} @{keyEq} (originalAnchor (l3r51OriginalSpanAtOffset body position)) = True) ->
      ( registryWellFormed @{nameEq} @{keyEq} (originalAnchor (l3r51OriginalSpanAtOffset body position)) = True,
        viewBindingsInvariant @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
          (dependencies (componentDependencies component)) view (registry (originalAnchor (l3r51OriginalSpanAtOffset body position))) = True )
    consume cutValid = case l3r52BoundaryCommitted body (openingOrPriorYield (l3r51OriginalSpanAtOffset body position)) of
      (actualParent ** actualBit ** actualTable ** life ** (found, committedHit)) =>
        (cutValid, l3r52CommittedValidity nameEq keyEq actor (originalAnchor (l3r51OriginalSpanAtOffset body position))
          (MkFiber component actualParent actualBit actualTable life) view found committedHit cutValid)
