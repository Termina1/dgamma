module DGamma.L2R73CheckedLaterAnchor

import Builtin
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R10PhaseScan
import DGamma.L2R72RootScanRead
import DGamma.L2R73AcceptedAnchorSeed
import Decidable.Equality

%default total
%unbound_implicits off

||| Preserve the queried native birth and the positive whole-tape check
||| even when its freshly computed anchor is absent. An affirmative anchor
||| instead carries the seed that actually satisfied the scanner at that cut.
public export
record CheckedLaterAnchor {name, key, world, error : Type} {value : key -> Type}
  (ne : DecEq name) (ke : DecEq key)
  {first, last : SystemState name key value world error} {run : Transitions first last}
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run)
  (slot : Nat) where
  constructor MkCheckedLaterAnchor
  laterRootRead : RootScanRead ne ke trail slot
  0 laterWholeChecked : phaseScanOk ne ke trail = True
  laterAnchorRead : Either (scannedAnchor laterRootRead = Nothing)
    (pack : AcceptedAnchorSeed ne ke trail
      (MkRootCatalogEntry slot (scannedRoot laterRootRead) (scannedComponent laterRootRead)) **
      scannedAnchor laterRootRead = Just (anchorCut pack))
