module DGamma.R248NativeWithdrawal

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP4DeletionGenerationScan
import DGamma.CP4DeletionGenerationUnique
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R248NativeControlPhase
import DGamma.R248DeleteUniqueLookup
import DGamma.R248ScanThroughOccurrence
import Decidable.Equality

%default total
%unbound_implicits off

||| A real checked Remove from an empty-origin history withdraws the stamp
||| obtained from its own pre-cut scan. Authenticate its earlier birth and
||| the exact post-cut absence. This is native removal, not canonical
||| closing-episode selection or disappearance from a later arbitrary cut.
public export
0 r248NativeWithdrawal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, end : SystemState name key value world error} -> {tape : Transitions initial end} ->
  AlignedTransitions name key world error value nameEq keyEq tape -> bindings (registry initial) = [] ->
  (selected : name) -> (hit : LocatedActionOccurrence (ORemove selected) tape) ->
  (stamp : RegistrationGeneration name **
    (lookupCurrentGeneration @{nameEq} selected (scanFinalLive (scanGenerations nameEq Z [] (beforeActionOccurrence hit))) = Just stamp,
     CurrentGenerationBirth name key world error value (beforeActionOccurrence hit) selected stamp,
     lookupCurrentGeneration @{nameEq} selected (scanFinalLive (scanGenerations nameEq Z [] (appendTransitions (beforeActionOccurrence hit)
       (MoreTransitions (locatedTransition hit) NoTransitions)))) = Nothing))
r248NativeWithdrawal {name} {key} {world} {error} {value} nameEq keyEq aligned empty selected hit =
  case r248NativeControlPhase nameEq keyEq aligned selected LocalRemove hit of
    (row ** (found, _)) => case currentDomainFromEmptyScan name key world error value nameEq keyEq (beforeActionOccurrence hit)
      (scanFinalOrdinal (scanGenerations nameEq Z [] (beforeActionOccurrence hit)))
      (scanFinalLive (scanGenerations nameEq Z [] (beforeActionOccurrence hit)))
      (generationScan (scanGenerations nameEq Z [] (beforeActionOccurrence hit)))
      (fst (alignedAppendSplit (beforeActionOccurrence hit) (MoreTransitions (locatedTransition hit) (afterActionOccurrence hit))
        (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym (actionOccurrenceDecomposition hit)) aligned)))
      empty selected row found of
        (stamp ** scanned) => (stamp ** (scanned,
          currentBirthFromGenerationScan name key world error value nameEq (beforeActionOccurrence hit)
            (scanFinalOrdinal (scanGenerations nameEq Z [] (beforeActionOccurrence hit)))
            (scanFinalLive (scanGenerations nameEq Z [] (beforeActionOccurrence hit)))
            (generationScan (scanGenerations nameEq Z [] (beforeActionOccurrence hit))) selected stamp scanned,
          trans (cong (lookupCurrentGeneration @{nameEq} selected) (r248ScanThroughOccurrence nameEq hit))
            (r248DeleteUniqueLookup nameEq selected (scanFinalLive (scanGenerations nameEq Z [] (beforeActionOccurrence hit)))
              (generationTraceScanPreservesUnique nameEq (generationScan (scanGenerations nameEq Z [] (beforeActionOccurrence hit))) UniqueNil))))
