module DGamma.L2R73SeedPhysicalRead

import Builtin
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R72NativeActionRead
import DGamma.L2R73AcceptedAnchorSeed
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The physical C11 read at the accepted seed's omega position. Its
||| release bit is independently observed with the SEED payload, not the
||| later root's payload and not a bounded-release-search member.
public export
record SeedPhysicalRead {name, key, world, error : Type} {value : key -> Type}
  {ne : DecEq name} {ke : DecEq key}
  {first, last : SystemState name key value world error} {run : Transitions first last}
  {trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run}
  {entry : RootCatalogEntry name key world error value}
  (pack : AcceptedAnchorSeed ne ke trail entry) where
  constructor MkSeedPhysicalRead
  seedActionRead : NativeActionRead run (pred (anchorCut pack))
  0 seedOwnGuard : ownChildReleaseStep ne ke (catalogComponent (seedEntry pack))
    (actionBeforeState (readOccurrence seedActionRead)) (readLabel seedActionRead) = True
