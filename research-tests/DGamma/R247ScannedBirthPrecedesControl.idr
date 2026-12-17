module DGamma.R247ScannedBirthPrecedesControl

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP4DeletionGenerationScan
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5O19SanctionedOpeningGuardSpike
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Strict chronology of a live generation read by the actual pre-control
||| scanner: its birth lies INSIDE that prefix, not at the control itself.
||| No ordinal identification between different traces is used.
public export
0 r247ScannedBirthPrecedesControl :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) ->
  {initial, end : SystemState name key value world error} -> {tape : Transitions initial end} ->
  {action : Action name key value world error} -> (hit : LocatedActionOccurrence action tape) ->
  (selected : name) -> (stamp : RegistrationGeneration name) ->
  lookupCurrentGeneration @{nameEq} selected (scanFinalLive (scanGenerations nameEq Z [] (beforeActionOccurrence hit))) = Just stamp ->
  LT (generationBirthOrdinal stamp) (locatedActionOrdinal hit)
r247ScannedBirthPrecedesControl {name} {key} {world} {error} {value} nameEq hit selected stamp equation =
  observe (scanGenerations nameEq Z [] (beforeActionOccurrence hit)) equation
  where
    0 observe : (scan : GenerationScanResult name key world error value nameEq Z [] (beforeActionOccurrence hit)) ->
      lookupCurrentGeneration @{nameEq} selected (scanFinalLive scan) = Just stamp ->
      LT (generationBirthOrdinal stamp) (locatedActionOrdinal hit)
    observe scan scanned =
      case currentBirthFromGenerationScan name key world error value nameEq (beforeActionOccurrence hit)
          (scanFinalOrdinal scan) (scanFinalLive scan) (generationScan scan) selected stamp scanned of
        authenticated => replace {p = \coordinate => LT coordinate (locatedActionOrdinal hit)}
          (sym (cong generationBirthOrdinal (currentBirthStampExact authenticated)))
          (o19LocatedOrdinalBound (currentLocatedBirth authenticated))
