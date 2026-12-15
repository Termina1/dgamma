module DGamma.L2R72OwnSeedAttachedRelease

import Data.DPair
import Data.List
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R3Attached
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R72DecodeNativeRelease
import DGamma.L2R72ReadRootOwnSeed
import DGamma.L2R72RootScanRead

%default total
%unbound_implicits off

||| A positive own seed proves a genuine pre-birth AttachedRelease on
||| the exact rescanned tape. This is local release evidence, not ATTACH.
export
0 ownSeedAttachedRelease : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {run : Transitions first last} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {slot : Nat} ->
  {trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run} ->
  (query : RootScanRead ne ke trail slot) -> (0 own : keyForcedObserved (scannedOwnSeed query) = True) ->
  (actor : name ** release : DGamma.L2R3Attached.AttachedRelease name key world error value ne actor run (scannedComponent query) **
    LT (locatedActionOrdinal (releaseOccurrence release)) (locatedActionOrdinal (scannedBirth query)))
ownSeedAttachedRelease {ne} {ke} query own = case readRootOwnSeed query own of
  (label ** hit ** (before, accepted)) => case decodeNativeRelease ne ke (scannedComponent query) label hit accepted of
    (actor ** release ** exact) => (actor ** release **
      replace {p = \slot => LT slot (locatedActionOrdinal (scannedBirth query))} (sym exact) before)
