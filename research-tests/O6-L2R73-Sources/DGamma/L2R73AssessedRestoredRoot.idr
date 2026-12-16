module DGamma.L2R73AssessedRestoredRoot

import Builtin
import Prelude.Types
import Prelude.Basics
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R72RootScanRead
import DGamma.L2R73CheckedLaterAnchor
import DGamma.L2R73CertifiedSeedPhase
import DGamma.L2R73SeedPhysicalRead
import DGamma.L2R3Attached
import DGamma.L2R72NativeActionRead
import DGamma.L2R73AcceptedAnchorSeed
import Data.List
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Executable native Root read and, if anchored, the selected seed with
||| its physical C11 read. The assessment is erased but indexed by that
||| executable observation: no invented successful branch or runtime proof.
public export
record AssessedRestoredRoot {name, key, world, error : Type} {value : key -> Type}
  (ne : DecEq name) (ke : DecEq key)
  {first, last : SystemState name key value world error} {run : Transitions first last}
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run) (slot : Nat) where
  constructor MkAssessedRestoredRoot
  assessedQuery : CheckedLaterAnchor ne ke trail slot
  assessedSeedRead : Maybe (pack : AcceptedAnchorSeed ne ke trail
    (MkRootCatalogEntry slot (scannedRoot (laterRootRead assessedQuery)) (scannedComponent (laterRootRead assessedQuery))) **
    SeedPhysicalRead pack)
  0 phaseAssessment : case assessedSeedRead of
    Nothing => (scannedAnchor (laterRootRead assessedQuery) = Nothing, Not (ForcedOnTrace ne ke trail slot))
    Just (pack ** _) => (scannedAnchor (laterRootRead assessedQuery) = Just (anchorCut pack), CertifiedSeedPhase pack)
