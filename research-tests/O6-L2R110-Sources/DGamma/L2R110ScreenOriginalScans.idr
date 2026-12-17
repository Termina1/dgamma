module DGamma.L2R110ScreenOriginalScans

import Data.DPair
import Data.List
import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R3ForcedClosure
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R7Classifier
import DGamma.L2R10PhaseScan
import DGamma.L2R72ExactRootCatalogEntry
import DGamma.L2R72ResearchTrail
import DGamma.L2R110OriginalScannerRefusal

%default total
%unbound_implicits off

||| Check precisely the selected original occurrence and whole original
||| phase guard before firing a relocation. No desired reached answer is tested.
export
screenOriginalScans : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {0 a, z : SystemState name key value world error} -> {0 tape : Transitions a z} ->
  {root : name} -> {moving : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert root Root moving) tape) ->
  (orig : DGamma.CP3.AvailabilityTrace name key world error value tape) ->
  Either (OriginalScannerRefusal ne ke orig (locatedActionOrdinal birth))
    (Subset Unit (\_ => (ForcedOnTrace ne ke (researchTrail orig) (locatedActionOrdinal birth),
      phaseScanOk ne ke (researchTrail orig) = True)))
screenOriginalScans {name} {key} {world} {error} {value} ne ke {tape} {root} {moving} birth orig =
  inspect (researchTrail orig) Refl
  where
    row : RootCatalogEntry name key world error value
    row = MkRootCatalogEntry (locatedActionOrdinal birth) root moving

    0 result : Type
    result = Either (OriginalScannerRefusal ne ke orig (locatedActionOrdinal birth))
      (Subset Unit (\_ => (ForcedOnTrace ne ke (researchTrail orig) (locatedActionOrdinal birth),
        phaseScanOk ne ke (researchTrail orig) = True)))

    phase : (0 forced : ForcedOnTrace ne ke (researchTrail orig) (locatedActionOrdinal birth)) ->
      (seen : Bool) -> (0 read : phaseScanOk ne ke (researchTrail orig) = seen) -> result
    phase forced False read = Left (OriginalPhaseRejected forced read)
    phase forced True read = Right (Element () (forced, read))

    force : (native : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value tape) ->
      (0 exact : native = researchTrail orig) ->
      (classified : ForcedClassificationAt name key world error value ne ke native row) ->
      (seen : Bool) -> (0 read : classifierObserved classified = seen) -> result
    force native exact classified False read = Left (OriginalNotForced
      (\derivation => absurd (trans (sym read) (classifierComplete classified
        (replace {p = \tr => ForcedOnTrace ne ke tr (locatedActionOrdinal birth)} (sym exact) derivation)))))
    force native exact classified True read = phase
      (replace {p = \tr => ForcedOnTrace ne ke tr (locatedActionOrdinal birth)} exact (classifierSound classified read))
      (phaseScanOk ne ke native) (cong (phaseScanOk ne ke) (sym exact))

    inspect : (native : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value tape) ->
      (0 exact : native = researchTrail orig) -> result
    inspect native exact = case observeForcedClassification ne ke native row
        (exactRootCatalogEntry native root moving (locatedActionOrdinal birth) birth Refl) of
      classified => force native exact classified (classifierObserved classified) Refl
