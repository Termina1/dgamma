module DGamma.L2R72RootScanRead

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R7Classifier

%default total
%unbound_implicits off

||| One native Root and its freshly recomputed scanner evidence. An own
||| release hit, inherited forcing and an anchor are different observations;
||| no field claims a production release license or an ATTACH bundle.
public export
record RootScanRead {name, key, world, error : Type} {value : key -> Type}
  (ne : DecEq name) (ke : DecEq key)
  {first, last : SystemState name key value world error} {run : Transitions first last}
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run) (slot : Nat) where
  constructor MkRootScanRead
  scannedRoot : name
  scannedComponent : Component key value world error
  scannedBirth : LocatedActionOccurrence (OInsert scannedRoot Root scannedComponent) run
  0 scannedBirthOrdinal : locatedActionOrdinal scannedBirth = slot
  scannedOwnSeed : KeyForcedAt name key world error value ne ke trail (MkRootCatalogEntry slot scannedRoot scannedComponent)
  scannedClosure : ForcedClassificationAt name key world error value ne ke trail (MkRootCatalogEntry slot scannedRoot scannedComponent)
  scannedAnchor : Maybe Nat
  0 scannedAnchorExact : anchorOf ne ke trail slot = scannedAnchor
