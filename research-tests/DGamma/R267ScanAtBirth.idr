module DGamma.R267ScanAtBirth

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP4DeletionGenerationScan
import DGamma.CP4DeletionInactiveInvariant
import DGamma.CP5O20NativeInsertEnvironmentSpike
import DGamma.R248ScanThroughOccurrence
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the newly current stamp from the actual prefix INCLUDING this
||| Insert, not from a guessed next ordinal or a pre-existing live row.
public export
0 r267ScanAtBirth : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (root : name) -> {component : Component key value world error} ->
  {initial, end : SystemState name key value world error} -> {tape : Transitions initial end} ->
  (birth : LocatedActionOccurrence (OInsert root Root component) tape) ->
  lookupCurrentGeneration @{nameEq} root (scanFinalLive (scanGenerations nameEq Z []
    (appendTransitions (beforeActionOccurrence birth) (MoreTransitions (locatedTransition birth) NoTransitions)))) =
    Just (locatedRegistrationGeneration birth)
r267ScanAtBirth nameEq root birth =
  trans (cong (lookupCurrentGeneration @{nameEq} root) (r248ScanThroughOccurrence nameEq birth))
    (trans (lookupPutCurrentSelf nameEq root
      (MkRegistrationGeneration root (scanFinalOrdinal (scanGenerations nameEq Z [] (beforeActionOccurrence birth))))
      (scanFinalLive (scanGenerations nameEq Z [] (beforeActionOccurrence birth))))
      (cong (\at => Just (MkRegistrationGeneration root at))
        (o20NativeScanCount (generationScan (scanGenerations nameEq Z [] (beforeActionOccurrence birth))))))
