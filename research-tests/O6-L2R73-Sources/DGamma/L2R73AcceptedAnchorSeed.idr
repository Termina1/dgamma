module DGamma.L2R73AcceptedAnchorSeed

import Builtin
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R10PhaseScan
import DGamma.L2R12PhaseAccepted
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| One catalog member on the checked tape and the actual seed selected
||| by phaseScanOk at its observed maximum. Seed and queried root are
||| distinct fields: inherited forcing need not be the queried root's own.
public export
record AcceptedAnchorSeed {name, key, world, error : Type} {value : key -> Type}
  (ne : DecEq name) (ke : DecEq key)
  {first, last : SystemState name key value world error} {run : Transitions first last}
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run)
  (entry : RootCatalogEntry name key world error value) where
  constructor MkAcceptedAnchorSeed
  0 checkedCatalog : phaseScanOk ne ke trail = True
  0 checkedEntry : Elem entry (scanRootCatalog 0 trail)
  anchorCut : Nat
  0 anchorObserved : anchorOf ne ke trail (catalogOrdinal entry) = Just anchorCut
  seedEntry : RootCatalogEntry name key world error value
  0 seedInCatalog : Elem seedEntry (scanRootCatalog 0 trail)
  0 seedCheck : phaseAnchorSeedCheck ne ke trail entry anchorCut seedEntry = True
