module DGamma.L2R73CertifiedSeedPhase

import Builtin
import Prelude.Types
import Prelude.Basics
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Phase
import DGamma.L2R3Attached
import DGamma.L2R72NativeActionRead
import DGamma.L2R73AcceptedAnchorSeed
import Data.List
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Preserve the scanner's actual seed and observed anchor in the rebuilt
||| phase, including the native core-width lower bound. This does not claim
||| that the release ended at the queried birth or licensed an ATTACH.
public export
record CertifiedSeedPhase {name, key, world, error : Type} {value : key -> Type}
  {ne : DecEq name} {ke : DecEq key}
  {first, last : SystemState name key value world error} {run : Transitions first last}
  {trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run}
  {entry : RootCatalogEntry name key world error value} (pack : AcceptedAnchorSeed ne ke trail entry) where
  constructor MkCertifiedSeedPhase
  certifiedPhase : ForcedRootPhase name key world error value ne ke trail entry
  0 phaseSeedPreserved : phaseSeed certifiedPhase = seedEntry pack
  0 certifiedAnchorCount : transitionCount (phasePrefix certifiedPhase) + transitionCount (phaseCore certifiedPhase) = anchorCut pack
  0 certifiedMinWidth : LTE 2 (transitionCount (phaseCore certifiedPhase))
