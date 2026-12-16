module DGamma.CP5L3R8BlockedCursorAccount

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R4BlockedOriginalCell
import DGamma.CP5L3R8ClosedCursorPlacement
import DGamma.CP5O20HistoryNameTransportSpike
import DGamma.Metatheory
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| One joint native account: both original cursor positions, their own
||| lawful later retirements, and the A9 image of the exact left choice.
||| The image need not be the chosen right discipline certificate.
public export
record L3R8BlockedCursorAccount
  (name, key, world, error : Type) (value : key -> Type)
  (protocol : RegistrationProtocol key value world error) (nameEq : DecEq name) (keyEq : DecEq key)
  {initial, leftFinal, rightFinal : SystemState name key value world error}
  {left : Transitions initial leftFinal} {right : Transitions initial rightFinal}
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right)
  (leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left)
  (rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right)
  (0 matched : GeneratedOrchestrationMatched name key world error value nameEq left right (generatedGenerationBijection inputs))
  {actor : name}
  (cell : BlockedSharedOriginalCell name key world error value nameEq keyEq inputs leftCapital rightCapital actor) where
  constructor MkL3R8BlockedCursorAccount
  leftPlacement : L3R8ClosedCursorPlacement name key world error value protocol nameEq keyEq left
    (historyLeftStamp (blockedBirthPair cell)) (blockedLeftClosing cell)
  rightPlacement : L3R8ClosedCursorPlacement name key world error value protocol nameEq keyEq right
    (historyRightStamp (blockedBirthPair cell)) (blockedRightClosing cell)
  0 placedA9 : (packet : LocatedGeneratedOrchestration name key world error value nameEq left **
    ( locatedActionOrdinal (generatedOccurrence packet) = locatedActionOrdinal (actualRetirement leftPlacement),
      generatedRemoval packet = False, generatedRemoval (generatedForward matched packet) = False,
      generatedCurrent packet = historyLeftStamp (blockedBirthPair cell),
      generatedCurrent (generatedForward matched packet) = historyRightStamp (blockedBirthPair cell),
      LT (generationBirthOrdinal (historyRightStamp (blockedBirthPair cell)))
        (locatedActionOrdinal (generatedOccurrence (generatedForward matched packet)))))
