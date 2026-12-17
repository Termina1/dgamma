module DGamma.CP5L3R7BlockedActivationDescent

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5L3R4BlockedOriginalCell
import DGamma.CP5L3R6BlockedClosedActivationCurrent
import DGamma.CP5L3R6BlockedDiscardOrigins
import DGamma.CP5L3R6BlockedParentBirthStamp
import DGamma.CP5L3R6ScannerDiscardOrigin
import DGamma.CP5O20HistoryNameTransportSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The earlier birth in the history recursion is genuinely at a smaller
||| PHYSICAL ordinal on each original: these are exactly the two scanner
||| activation-parent stamps and the two classified child stamps. This is
||| not a proof ancestor agreement transports to two discarded descendants.
export
0 l3r7BlockedActivationDescent :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {protocol : RegistrationProtocol key value world error} ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {left : Transitions initial leftFinal} -> {right : Transitions initial rightFinal} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq left right} ->
  {leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left} ->
  {rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right} ->
  {actor : name} ->
  (0 uniqueL : UniqueRawNameInsertions name key world error value nameEq keyEq left) ->
  (0 uniqueR : UniqueRawNameInsertions name key world error value nameEq keyEq right) ->
  (cell : BlockedSharedOriginalCell name key world error value nameEq keyEq inputs leftCapital rightCapital actor) ->
  ( LT (generationBirthOrdinal (activationParentGeneration (discardActivation (fst (l3r6BlockedDiscardOrigins cell)))))
      (generationBirthOrdinal (historyLeftStamp (blockedBirthPair cell))),
    LT (generationBirthOrdinal (activationParentGeneration (discardActivation (snd (l3r6BlockedDiscardOrigins cell)))))
      (generationBirthOrdinal (historyRightStamp (blockedBirthPair cell))))
l3r7BlockedActivationDescent uniqueL uniqueR cell =
  case l3r6BlockedParentBirthStamp uniqueL uniqueR cell of
    (leftParent ** rightParent ** (leftFound, rightFound, _, _, leftSmaller, rightSmaller)) =>
      case l3r6BlockedClosedActivationCurrent uniqueL uniqueR cell of
        (leftActivation, rightActivation) =>
          ( replace {p = \earlier => LT earlier (generationBirthOrdinal (historyLeftStamp (blockedBirthPair cell)))}
              (cong generationBirthOrdinal (justInjective (trans (sym leftFound) leftActivation)))
              (replace {p = LT (generationBirthOrdinal leftParent)}
                (cong generationBirthOrdinal (deletedOccurrenceGeneration (blockedLeftClosing cell))) leftSmaller),
            replace {p = \earlier => LT earlier (generationBirthOrdinal (historyRightStamp (blockedBirthPair cell)))}
              (cong generationBirthOrdinal (justInjective (trans (sym rightFound) rightActivation)))
              (replace {p = LT (generationBirthOrdinal rightParent)}
                (cong generationBirthOrdinal (deletedOccurrenceGeneration (blockedRightClosing cell))) rightSmaller))
