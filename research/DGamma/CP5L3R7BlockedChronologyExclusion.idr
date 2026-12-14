module DGamma.CP5L3R7BlockedChronologyExclusion

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5L3R4BlockedOriginalCell
import DGamma.CP5L3R7ClosedParentChronology
import DGamma.CP5O20GlobalActivationHistorySpike
import DGamma.CP5O20ChronologyPairingSpike
import DGamma.CP5O20HistoryNameTransportSpike
import DGamma.Metatheory
import Control.Relation
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| For a real blocked original cell both native histories exclude a same-
||| parent retained event at the actual classified stamp. This uses the
||| ORIGINAL scanner's chronology and exact physical first closes, not the
||| lack of an origin in the later deletion/sort replay.
export
0 l3r7BlockedChronologyExclusion :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {protocol : RegistrationProtocol key value world error} ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {left : Transitions initial leftFinal} -> {right : Transitions initial rightFinal} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq left right} ->
  {leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left} ->
  {rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right} ->
  (scanner : AcceptedDeletionScannerCapital name key world error value protocol nameEq keyEq
    left right inputs leftCapital rightCapital) ->
  {actor : name} ->
  (cell : BlockedSharedOriginalCell name key world error value nameEq keyEq inputs leftCapital rightCapital actor) ->
  (leftEvents : List (RegistrationEvent name key world error value) **
   rightEvents : List (RegistrationEvent name key world error value) **
    ( O20NativeActivationScan nameEq Z emptyRegistrationIndex left (leftFinalIndex (generatedRegistrationTree inputs)) leftEvents,
      O20NativeActivationScan nameEq Z emptyRegistrationIndex right (rightFinalIndex (generatedRegistrationTree inputs)) rightEvents,
      O20ChronologyPairing (generatedGenerationBijection inputs) leftEvents rightEvents,
      ((event : RegistrationEvent name key world error value) -> Elem event leftEvents ->
        eventParent event = deletedParent (blockedLeftClosing cell) ->
        Not (eventChildGeneration event = historyLeftStamp (blockedBirthPair cell))),
      ((event : RegistrationEvent name key world error value) -> Elem event rightEvents ->
        eventParent event = deletedParent (blockedRightClosing cell) ->
        Not (eventChildGeneration event = historyRightStamp (blockedBirthPair cell)))))
l3r7BlockedChronologyExclusion {name} {key} {world} {error} {value}
  {nameEq} {keyEq} {protocol} {left} {right} {inputs} {leftCapital} {rightCapital} scanner cell =
    case o20NativeChronologiesPaired (acceptedRegistrationTrace scanner) of
      (leftEvents ** rightEvents ** (leftNative, rightNative, paired)) =>
        (leftEvents ** rightEvents ** (leftNative, rightNative, paired,
          exclude left (capitalPremises leftCapital) (blockedLeftClosing cell)
            (leftFinalIndex (generatedRegistrationTree inputs)) leftEvents leftNative,
          exclude right (capitalPremises rightCapital) (blockedRightClosing cell)
            (rightFinalIndex (generatedRegistrationTree inputs)) rightEvents rightNative))
  where
    0 exclude : {end : SystemState name key value world error} ->
      (tape : Transitions initial end) ->
      (localCapital : CanonicalizationPremises name key world error value protocol nameEq keyEq tape) ->
      {stamp : RegistrationGeneration name} ->
      (closed : DeletedGenerationClassification name key world error value nameEq tape stamp) ->
      (index : RegistrationIndexState name) ->
      (events : List (RegistrationEvent name key world error value)) ->
      (0 native : O20NativeActivationScan nameEq Z emptyRegistrationIndex tape index events) ->
      (event : RegistrationEvent name key world error value) -> Elem event events ->
      eventParent event = deletedParent closed -> Not (eventChildGeneration event = stamp)
    exclude tape localCapital closed index events native event member sameParent sameStamp =
      case l3r7ClosedParentChronology nameEq keyEq protocol tape localCapital closed index events native of
        (_ ** closedAt ** (_, birthBefore, _, _, retainedAfter)) =>
          succNotLTEpred (transitive birthBefore (lteSuccLeft
            (replace {p = LT closedAt}
              (cong generationBirthOrdinal (trans sameStamp (sym (deletedOccurrenceGeneration closed))))
              (retainedAfter event member sameParent))))
