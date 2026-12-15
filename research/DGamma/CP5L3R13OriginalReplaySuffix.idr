module DGamma.CP5L3R13OriginalReplaySuffix

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import Decidable.Equality

%default total
%unbound_implicits off

||| The exact suffix of the original O21 premise telescope after A9. No
||| replay tape or occurrence term can be substituted after choosing a bridge.
public export
record L3R13OriginalReplaySuffix
  (name, key, world, error : Type) (value : key -> Type)
  (protocol : RegistrationProtocol key value world error) (nameEq : DecEq name) (keyEq : DecEq key)
  {initial, leftFinal, rightFinal : SystemState name key value world error}
  (left : Transitions initial leftFinal) (right : Transitions initial rightFinal)
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right)
  (leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left)
  (rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right) where
  constructor L3R13ReplaySuffix
  scannerCapital : AcceptedDeletionScannerCapital name key world error value protocol nameEq keyEq
    left right inputs leftCapital rightCapital
  originalReplayedFinal : SystemState name key value world error
  originalReplayedTape : Transitions initial originalReplayedFinal
  originalReplayRelation : RelationalReplayCorrespondence name key world error value
    (canonicalTrace (canonicalSchedule leftCapital)) originalReplayedTape
  originalReplayEndpoint : RelationalReplayEndpoint name key world error value nameEq keyEq
    (canonicalFinal (canonicalSchedule leftCapital)) originalReplayedFinal
  originalReplayOccurrences : ActionRegistrationReplayCorrespondence name key world error value
    (canonicalTrace (canonicalSchedule leftCapital)) originalReplayedTape
  originalReplayBridge : ReplayedCanonicalEndpointBridge name key world error value protocol nameEq keyEq
    left right inputs leftCapital originalReplayedTape originalReplayOccurrences rightCapital
