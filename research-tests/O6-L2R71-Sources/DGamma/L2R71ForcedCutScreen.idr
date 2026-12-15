module DGamma.L2R71ForcedCutScreen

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
import DGamma.L2R71ScannerForcingReason

%default total
%unbound_implicits off

||| First stage of a proposed motion admissibility check. A blocked cut
||| is rejected regardless of forcing. An open cut records the own/inherited
||| distinction but NEVER yields a ReleaseAtBirth, an AttachedBundleOccurrence,
||| an actual restored trace, or preservation of its other phases.
export
0 forcedCutScreen : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {run : Transitions first last} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (root : name) -> (comp : Component key value world error) ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) run) ->
  (scanner : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run) ->
  (cuts : DGamma.CP3.AvailabilityTrace name key world error value (beforeActionOccurrence birth)) ->
  (earlier : Nat) -> (0 strict : LT earlier (locatedActionOrdinal birth)) ->
  (0 forced : ForcedOnTrace ne ke scanner (locatedActionOrdinal birth)) ->
  Either (DGamma.CP3.rootCutCompatible name key world error value ne ke comp earlier cuts = False)
    (DGamma.CP3.rootCutCompatible name key world error value ne ke comp earlier cuts = True,
     Either (keyForcedOrdinal ne ke scanner (locatedActionOrdinal birth) = True)
       (keyForcedOrdinal ne ke scanner (locatedActionOrdinal birth) = False,
        (seed : Nat ** (Elem seed (map catalogOrdinal (scanRootCatalog 0 scanner)),
          keyForcedOrdinal ne ke scanner seed = True, LT seed (locatedActionOrdinal birth)))))
forcedCutScreen {name} {key} {world} {error} {value} ne ke root comp birth scanner cuts earlier strict forced =
  observed (DGamma.CP3.rootCutCompatible name key world error value ne ke comp earlier cuts) Refl
  where
    0 observed : (flag : Bool) ->
      (0 read : DGamma.CP3.rootCutCompatible name key world error value ne ke comp earlier cuts = flag) ->
      Either (DGamma.CP3.rootCutCompatible name key world error value ne ke comp earlier cuts = False)
        (DGamma.CP3.rootCutCompatible name key world error value ne ke comp earlier cuts = True,
         Either (keyForcedOrdinal ne ke scanner (locatedActionOrdinal birth) = True)
           (keyForcedOrdinal ne ke scanner (locatedActionOrdinal birth) = False,
            (seed : Nat ** (Elem seed (map catalogOrdinal (scanRootCatalog 0 scanner)),
              keyForcedOrdinal ne ke scanner seed = True, LT seed (locatedActionOrdinal birth)))))
    observed False read = Left read
    observed True read = Right (read, scannerForcingReason ne ke scanner (locatedActionOrdinal birth) forced)
