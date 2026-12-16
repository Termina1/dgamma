module DGamma.CP5L3R18FixedBirthEvidence

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R18MatchedResidentBirth
import DGamma.CP5L3R18ResidentBirthDemand
import Decidable.Equality

%default total
%unbound_implicits off

||| Additional evidence for the original fixed-map interface, at R17's
||| concrete host. The cursors reify the exact original tapes, not alternate
||| executions merely ending at the same state. Backward coverage cannot be
||| inferred from the forward demand on potentially vestigial left rows.
public export
record L3R18FixedBirthEvidence
  {nameEq : DecEq Nat} {keyEq : DecEq Void}
  {firstL, firstR, endL, endR : SystemState Nat Void (const Unit) Unit Void}
  {tapeL : Transitions firstL endL} {tapeR : Transitions firstR endR}
  (protocol : RegistrationProtocol Void (const Unit) Unit Void)
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) where
  constructor MkL3R18FixedBirthEvidence
  actionsL : List (Action Nat Void (const Unit) Unit Void)
  actionsR : List (Action Nat Void (const Unit) Unit Void)
  left : L3R15Cursor nameEq keyEq actionsL endL
  right : L3R15Cursor nameEq keyEq actionsR endR
  0 exactLeft : (the (first : SystemState Nat Void (const Unit) Unit Void ** Transitions first endL)
    (cutState left ** cutTape left)) = (firstL ** tapeL)
  0 exactRight : (the (first : SystemState Nat Void (const Unit) Unit Void ** Transitions first endR)
    (cutState right ** cutTape right)) = (firstR ** tapeR)
  0 forwardBirths : L3R18ResidentBirthDemand protocol left right
    (leftFinalGenerations (generatedRegistrationTree inputs))
    (rightFinalGenerations (generatedRegistrationTree inputs))
    (leftDeletedGenerations (generatedRegistrationTree inputs))
    (renameForward (currentNameBijection (endpointRenaming inputs)))
  0 backwardBirths : L3R18ResidentBirthDemand protocol right left
    (rightFinalGenerations (generatedRegistrationTree inputs))
    (leftFinalGenerations (generatedRegistrationTree inputs))
    (rightDeletedGenerations (generatedRegistrationTree inputs))
    (renameBackward (currentNameBijection (endpointRenaming inputs)))
