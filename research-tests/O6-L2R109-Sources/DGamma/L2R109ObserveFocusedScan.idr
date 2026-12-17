module DGamma.L2R109ObserveFocusedScan

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R7Classifier
import DGamma.L2R10PhaseScan
import DGamma.L2R72ResearchTrail
import DGamma.L2R72ExactRootCatalogEntry
import DGamma.L2R109FocusedScan

%default total
%unbound_implicits off

||| Actually observe each native predicate on the supplied tape. An
||| observed False is retained, not replaced with the original's answer.
export
observeFocusedScan : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (root : name) -> (moving : Component key value world error) -> (slot : Nat) ->
  {0 a, z : SystemState name key value world error} -> {0 tape : Transitions a z} ->
  (trail : DGamma.CP3.AvailabilityTrace name key world error value tape) ->
  (0 site : LocatedActionOccurrence (OInsert root Root moving) tape) ->
  (0 exact : locatedActionOrdinal site = slot) -> FocusedScan ne ke trail root moving slot
observeFocusedScan {name} {key} {world} {error} {value} ne ke root moving slot {tape} trail site exact =
  scan (researchTrail trail) Refl
  where
    scan : (native : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value tape) ->
      (0 same : native = researchTrail trail) -> FocusedScan ne ke trail root moving slot
    scan native same = ObservedFocusedScan
      (replace {p = \seen => ForcedClassificationAt name key world error value ne ke seen (MkRootCatalogEntry slot root moving)} same
        (observeForcedClassification ne ke native (MkRootCatalogEntry slot root moving)
          (exactRootCatalogEntry native root moving slot site exact)))
      (phaseScanOk ne ke native) (cong (phaseScanOk ne ke) (sym same))
      (rootDistance ne ke native slot) (cong (\seen => rootDistance ne ke seen slot) (sym same))
