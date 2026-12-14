module DGamma.R248GeneratedRetirementFromHit

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP4DeletionGenerationScan
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5GeneratedOrchestrationMatched
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce an authentic A9 retirement packet from a checked child hit.
||| No generation or history mapping is supplied: use its own empty-origin
||| scan, keeping the resulting scalar current observation for the caller.
public export
0 r248GeneratedRetirementFromHit :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, end : SystemState name key value world error} -> {tape : Transitions initial end} ->
  AlignedTransitions name key world error value nameEq keyEq tape -> bindings (registry initial) = [] ->
  (child, parent : name) -> (hit : LocatedActionOccurrence (ORetire child) tape) ->
  (row : Fiber name key value world error) -> lookupFiber @{nameEq} child (registry (actionBeforeState hit)) = Just row ->
  fiberParent row = ChildOf parent ->
  (packet : LocatedGeneratedOrchestration name key world error value nameEq tape **
    (generatedRemoval packet = False, locatedActionOrdinal (generatedOccurrence packet) = locatedActionOrdinal hit,
     lookupCurrentGeneration @{nameEq} child (scanFinalLive (scanGenerations nameEq Z [] (beforeActionOccurrence hit))) = Just (generatedCurrent packet)))
r248GeneratedRetirementFromHit {name} {key} {world} {error} {value} nameEq keyEq aligned empty child parent hit row found attached =
  case currentDomainFromEmptyScan name key world error value nameEq keyEq (beforeActionOccurrence hit)
    (scanFinalOrdinal (scanGenerations nameEq Z [] (beforeActionOccurrence hit)))
    (scanFinalLive (scanGenerations nameEq Z [] (beforeActionOccurrence hit)))
    (generationScan (scanGenerations nameEq Z [] (beforeActionOccurrence hit)))
    (fst (alignedAppendSplit (beforeActionOccurrence hit) (MoreTransitions (locatedTransition hit) (afterActionOccurrence hit))
      (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym (actionOccurrenceDecomposition hit)) aligned)))
    empty child row found of
      (stamp ** scanned) => (MkLocatedGeneratedOrchestration child False hit row parent found attached
        (scanFinalOrdinal (scanGenerations nameEq Z [] (beforeActionOccurrence hit)))
        (scanFinalLive (scanGenerations nameEq Z [] (beforeActionOccurrence hit)))
        (generationScan (scanGenerations nameEq Z [] (beforeActionOccurrence hit))) stamp scanned ** (Refl, Refl, scanned))
