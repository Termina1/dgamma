module DGamma.R247ReachedRootLiveAtControl

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionGenerationScan
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R246ObservedCutScanner
import DGamma.R247ScannedBirthPrecedesControl
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| On a single authentic reached tape the control's scanned current
||| stamp is the very stamp of a chosen actual root birth of that name.
||| Uniqueness is used only within this tape, never across moved ordinals.
public export
0 r247ReachedRootLiveAtControl :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, end : SystemState name key value world error} -> {tape : Transitions initial end} ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq tape ->
  UniqueRawNameInsertions name key world error value nameEq keyEq tape ->
  (root : name) -> {component : Component key value world error} ->
  (rootBirth : LocatedActionOccurrence (OInsert root Root component) tape) ->
  {action : Action name key value world error} -> (hit : LocatedActionOccurrence action tape) ->
  (row : Fiber name key value world error) -> lookupFiber @{nameEq} root (registry (actionBeforeState hit)) = Just row ->
  (observedBirth : LocatedActionOccurrence (OInsert root (fiberParent row) (fiberComponent row)) tape) ->
  (lookupCurrentGeneration @{nameEq} root (scanFinalLive (scanGenerations nameEq Z [] (beforeActionOccurrence hit))) =
    Just (locatedRegistrationGeneration rootBirth), LT (locatedActionOrdinal rootBirth) (locatedActionOrdinal hit))
r247ReachedRootLiveAtControl protocol nameEq keyEq bundle unique root {component} rootBirth hit row found observedBirth =
  case r246ObservedCutScanner protocol nameEq keyEq bundle unique hit root row found observedBirth of
    (stamp ** (scanned, stampIsObserved)) => certify stamp scanned (trans stampIsObserved
      (cong (MkRegistrationGeneration root) (uniqueInsertionPosition unique root (fiberParent row) Root
        (fiberComponent row) component observedBirth rootBirth)))
  where
    0 certify : (stamp : RegistrationGeneration name) ->
      lookupCurrentGeneration @{nameEq} root (scanFinalLive (scanGenerations nameEq Z [] (beforeActionOccurrence hit))) = Just stamp ->
      stamp = locatedRegistrationGeneration rootBirth ->
      (lookupCurrentGeneration @{nameEq} root (scanFinalLive (scanGenerations nameEq Z [] (beforeActionOccurrence hit))) =
        Just (locatedRegistrationGeneration rootBirth), LT (locatedActionOrdinal rootBirth) (locatedActionOrdinal hit))
    certify stamp scanned same =
      (trans scanned (cong Just same),
       replace {p = \coordinate => LT coordinate (locatedActionOrdinal hit)} (cong generationBirthOrdinal same)
        (r247ScannedBirthPrecedesControl nameEq hit root stamp scanned))
