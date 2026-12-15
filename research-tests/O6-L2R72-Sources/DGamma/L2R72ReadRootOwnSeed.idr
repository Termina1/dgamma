module DGamma.L2R72ReadRootOwnSeed

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R23SelectedPhase
import DGamma.L2R72RootScanRead
import DGamma.L2R72ReadReleaseWindow

%default total
%unbound_implicits off

||| Decode the positive own-key seed of this rescanned native Root.
||| The selected release precedes the root's actual physical ordinal;
||| positive inherited closure alone cannot call this decoder.
export
0 readRootOwnSeed : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {run : Transitions first last} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {slot : Nat} ->
  {trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run} ->
  (query : RootScanRead ne ke trail slot) -> (0 own : keyForcedObserved (scannedOwnSeed query) = True) ->
  (label : Action name key value world error ** hit : LocatedActionOccurrence label run **
    (LT (locatedActionOrdinal hit) (locatedActionOrdinal (scannedBirth query)),
      ownChildReleaseStep ne ke (scannedComponent query) (actionBeforeState hit) label = True))
readRootOwnSeed {name} {key} {world} {error} {value} {run} {ne} {ke} {slot} {trail} query own = readWitness (releaseWhenForced (scannedOwnSeed query) own)
  where
    0 readWitness : ReleaseWitness (scanReleaseOrdinals ne ke (scannedComponent query) 0 slot trail) ->
      (label : Action name key value world error ** hit : LocatedActionOccurrence label run **
        (LT (locatedActionOrdinal hit) (locatedActionOrdinal (scannedBirth query)),
          ownChildReleaseStep ne ke (scannedComponent query) (actionBeforeState hit) label = True))
    readWitness (MkReleaseWitness release member) =
      case readReleaseWindow ne ke (scannedComponent query) 0 slot run release
        (replace {p = Elem release} (releaseScanFromWindow ne ke (scannedComponent query) 0 slot trail) member) of
        (label ** hit ** (_, bounded, accepted)) => (label ** hit **
          (replace {p = LT (locatedActionOrdinal hit)} (sym (scannedBirthOrdinal query)) bounded, accepted))
