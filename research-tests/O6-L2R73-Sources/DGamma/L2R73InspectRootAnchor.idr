module DGamma.L2R73InspectRootAnchor

import Builtin
import Prelude.Types
import Prelude.Basics
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R10PhaseScan
import DGamma.L2R72RootScanRead
import DGamma.L2R72ExactRootCatalogEntry
import DGamma.L2R6Anchors
import DGamma.L2R73AcceptedAnchorSeed
import DGamma.L2R73AcceptAnchorSeed
import DGamma.L2R73CheckedLaterAnchor
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Authenticate the queried row by its physical Root occurrence. Inspect
||| the recorded anchor as data, and, only at Just, execute seed selection.
export
inspectRootAnchor : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {run : Transitions first last} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run) ->
  {slot : Nat} -> (0 checked : phaseScanOk ne ke trail = True) ->
  (query : RootScanRead ne ke trail slot) -> CheckedLaterAnchor ne ke trail slot
inspectRootAnchor ne ke trail {slot} checked query = see (scannedAnchor query) Refl
  where
    finish : (pack : AcceptedAnchorSeed ne ke trail
      (MkRootCatalogEntry slot (scannedRoot query) (scannedComponent query))) -> CheckedLaterAnchor ne ke trail slot
    finish pack = case decEq @{the (DecEq (Maybe Nat)) %search}
      (scannedAnchor query) (Just (anchorCut pack)) of
        Yes equal => MkCheckedLaterAnchor query checked (Right (pack ** equal))
        No different => void (different (trans (sym (scannedAnchorExact query)) (anchorObserved pack)))

    see : (observed : Maybe Nat) -> (read : scannedAnchor query = observed) -> CheckedLaterAnchor ne ke trail slot
    see Nothing read = MkCheckedLaterAnchor query checked (Left read)
    see (Just anchor) read = finish (acceptAnchorSeed ne ke trail
      (MkRootCatalogEntry slot (scannedRoot query) (scannedComponent query))
      (exactRootCatalogEntry trail (scannedRoot query) (scannedComponent query) slot
        (scannedBirth query) (scannedBirthOrdinal query)) checked anchor (trans (scannedAnchorExact query) read))
