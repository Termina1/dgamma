module DGamma.L2R73SeedReleaseHistory

import Builtin
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R10PhaseScan
import DGamma.L2R3Attached
import DGamma.L2R73SeedPhysicalRead
import DGamma.L2R72NativeActionRead
import DGamma.L2R73AcceptedAnchorSeed
import Data.List
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The source-aware actor, global Remove occurrence and accepted contiguous
||| history at that same release. The native action read is retained as an
||| index: a different arbitrary overlapping release cannot replace it.
public export
record SeedReleaseHistory {name, key, world, error : Type} {value : key -> Type}
  {ne : DecEq name} {ke : DecEq key}
  {first, last : SystemState name key value world error} {run : Transitions first last}
  {trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run}
  {entry : RootCatalogEntry name key world error value}
  {pack : AcceptedAnchorSeed ne ke trail entry} (seen : SeedPhysicalRead pack) where
  constructor MkSeedReleaseHistory
  releaseActor : name
  nativeSeedRelease : DGamma.L2R3Attached.AttachedRelease name key world error value ne releaseActor run
    (catalogComponent (seedEntry pack))
  0 exactSelectedOrdinal : locatedActionOrdinal (releaseOccurrence nativeSeedRelease) = pred (anchorCut pack)
  0 nativeActorAtRemove : phaseActionOwner ne (actionBeforeState (releaseOccurrence nativeSeedRelease))
    (ORemove (releasedChild nativeSeedRelease)) = Just releaseActor
  0 earlierLifeAccepted : phaseReleaseCheck ne releaseActor 0 (locatedActionOrdinal (releaseOccurrence nativeSeedRelease))
    False (phaseEvents ne trail) = True
