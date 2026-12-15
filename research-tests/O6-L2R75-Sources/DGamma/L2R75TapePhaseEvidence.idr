module DGamma.L2R75TapePhaseEvidence

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R10PhaseScan
import Data.List
import Data.List.Elem
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R73AcceptedAnchorSeed
import DGamma.L2R73CertifiedSeedPhase

%default total
%unbound_implicits off

||| Whole verification is specific to this native availability trail.
||| Every *forced* catalog member retains R73's accepted seed and its actual
||| CertifiedSeedPhase. Neither an unforced member nor ATTACH is inferred.
public export
record TapePhaseEvidence {name, key, world, error : Type} {value : key -> Type}
  (ne : DecEq name) (ke : DecEq key)
  {first, last : SystemState name key value world error} {run : Transitions first last}
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run) where
  constructor MkTapePhaseEvidence
  0 wholePhaseCheck : phaseScanOk ne ke trail = True
  0 tapeForcedPhase : (entry : RootCatalogEntry name key world error value) ->
    (0 member : Elem entry (scanRootCatalog 0 trail)) ->
    (0 forced : ForcedOnTrace ne ke trail (catalogOrdinal entry)) ->
    (pack : AcceptedAnchorSeed ne ke trail entry ** CertifiedSeedPhase pack)
