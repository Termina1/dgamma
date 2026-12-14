module DGamma.CP5L3R8OpenBlockedRow

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R4BlockedOriginalCell
import DGamma.CP5L3R6BlockedDiscardOrigins
import DGamma.CP5L3R6ScannerDiscardOrigin
import DGamma.CP5L3R8BlockedCursorAccount
import DGamma.CP5L3R8CatalogShape
import DGamma.CP5L3R8ClosedCursorPlacement
import DGamma.CP5L3R8DiscardAncestry
import DGamma.CP5L3R8YieldCursorAt
import DGamma.CP5O20HistoryNameTransportSpike
import DGamma.Metatheory
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Evidence of an unresolved original row, not evidence that the row is
||| false. The native output rank and finite metadata agree while pending
||| cursor observations differ. Full equality of the outputs is still open.
public export
record L3R8OpenBlockedRow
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
  constructor MkL3R8OpenBlockedRow
  openAccount : L3R8BlockedCursorAccount name key world error value protocol nameEq keyEq inputs leftCapital rightCapital matched cell
  0 openParentsPaired : generationForward (generatedGenerationBijection inputs)
    (activationParentGeneration (discardActivation (fst (l3r6BlockedDiscardOrigins cell)))) =
    activationParentGeneration (discardActivation (snd (l3r6BlockedDiscardOrigins cell)))
  0 openEarlier : Maybe (L3R8DiscardAncestry name key world error value nameEq left right (generatedGenerationBijection inputs)
    (activationParentGeneration (discardActivation (fst (l3r6BlockedDiscardOrigins cell))))
    (activationParentGeneration (discardActivation (snd (l3r6BlockedDiscardOrigins cell)))))
  0 openParentProgram : Maybe (fiberComponent (parentFiberAtYield (locatedYield (leftPlacement openAccount))) =
    fiberComponent (parentFiberAtYield (locatedYield (rightPlacement openAccount))))
  0 openTagsDiffer : Not (yieldTag (locatedYield (leftPlacement openAccount)) = yieldTag (locatedYield (rightPlacement openAccount)))
  0 openRanksAgree : childRegistrationRank (locatedYield (leftPlacement openAccount)) = childRegistrationRank (locatedYield (rightPlacement openAccount))
  0 openOutputShape : l3r8CatalogShape (deletedComponent (blockedLeftClosing cell)) = l3r8CatalogShape (deletedComponent (blockedRightClosing cell))
  0 openSourceCursorDifferent : Not
    (l3r8YieldCursorAt nameEq (deletedParent (blockedLeftClosing cell)) (registrationBefore (deletedOccurrence (blockedLeftClosing cell))) =
     l3r8YieldCursorAt nameEq (deletedParent (blockedRightClosing cell)) (registrationBefore (deletedOccurrence (blockedRightClosing cell))))
  0 openTargetCursorDifferent : Not
    (l3r8YieldCursorAt nameEq (deletedParent (blockedLeftClosing cell)) (registrationAfter (deletedOccurrence (blockedLeftClosing cell))) =
     l3r8YieldCursorAt nameEq (deletedParent (blockedRightClosing cell)) (registrationAfter (deletedOccurrence (blockedRightClosing cell))))
