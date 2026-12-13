module DGamma.CP5L3R4BlockedOriginalCell

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5O20HistoryNameTransportSpike
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Residue of a shared-present original endpoint comparison. Record the
||| actual child, forced accepted current pair, and exact closed births.
||| No equality between the two distinct parents or components is stored.
public export
record BlockedSharedOriginalCell
  (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (keyEq : DecEq key)
  {protocol : RegistrationProtocol key value world error}
  {initial, leftFinal, rightFinal : SystemState name key value world error}
  {left : Transitions initial leftFinal} {right : Transitions initial rightFinal}
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right)
  (leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left)
  (rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right)
  (actor : name) where
  constructor MkBlockedSharedOriginalCell
  0 blockedLeftWithdrawn : Elem actor (endpointWithdrawnNames (canonicalEndpoint (canonicalSchedule leftCapital)))
  0 blockedRightWithdrawn : Elem (renameForward (expectedBridgeBijection inputs) actor)
    (endpointWithdrawnNames (canonicalEndpoint (canonicalSchedule rightCapital)))
  blockedLeftFiber : Fiber name key value world error
  blockedRightFiber : Fiber name key value world error
  0 blockedLeftLookup : lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor
    (registry leftFinal) = Just blockedLeftFiber
  0 blockedRightLookup : lookupFiber {name} {key} {value} {world} {error} @{nameEq}
    (renameForward (expectedBridgeBijection inputs) actor) (registry rightFinal) = Just blockedRightFiber
  0 blockedChild : Either
    (child : name ** fiber : Fiber name key value world error **
      (lookupFiber {name} {key} {value} {world} {error} @{nameEq} child (registry leftFinal) = Just fiber,
       fiberParent fiber = ChildOf actor))
    (child : name ** fiber : Fiber name key value world error **
      (lookupFiber {name} {key} {value} {world} {error} @{nameEq} child (registry rightFinal) = Just fiber,
       fiberParent fiber = ChildOf (renameForward (expectedBridgeBijection inputs) actor)))
  blockedBirthPair : O20HistoryBirthPair name key world error value (generatedGenerationBijection inputs) left right
    actor (renameForward (expectedBridgeBijection inputs) actor)
  0 blockedLeftMetadata :
    (currentBirthParent (historyLeftBirth blockedBirthPair), currentBirthComponent (historyLeftBirth blockedBirthPair)) =
    (fiberParent blockedLeftFiber, fiberComponent blockedLeftFiber)
  0 blockedRightMetadata :
    (currentBirthParent (historyRightBirth blockedBirthPair), currentBirthComponent (historyRightBirth blockedBirthPair)) =
    (fiberParent blockedRightFiber, fiberComponent blockedRightFiber)
  blockedLeftClosing : DeletedGenerationClassification name key world error value nameEq left (historyLeftStamp blockedBirthPair)
  blockedRightClosing : DeletedGenerationClassification name key world error value nameEq right (historyRightStamp blockedBirthPair)
  0 blockedLeftNotRetained : NoParentUnload (deletedParent blockedLeftClosing)
    (afterRegistration (deletedOccurrence blockedLeftClosing)) -> Void
  0 blockedRightNotRetained : NoParentUnload (deletedParent blockedRightClosing)
    (afterRegistration (deletedOccurrence blockedRightClosing)) -> Void
