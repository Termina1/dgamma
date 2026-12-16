module DGamma.L2R109ObserveWholeScans

import Data.DPair
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R72PhysicalCut
import DGamma.L2R72ResearchTrail
import DGamma.L2R75NativeRequests
import DGamma.L2R108OldRequestWord
import DGamma.L2R108ReachedCore
import DGamma.L2R109ReplayedSuffix
import DGamma.L2R109WholeRelocation
import DGamma.L2R109CatalogRequests
import DGamma.L2R109EarlyRootSite
import DGamma.L2R109OldRootOrdinal
import DGamma.L2R109FocusedScan
import DGamma.L2R109ObserveFocusedScan

%default total
%unbound_implicits off

||| Recheck original and reached forcing, phase and distance on their
||| respective retained trails; original full availability is explicit.
export
observeWholeScans : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 a, z : SystemState name key value world error} -> {0 tape : Transitions a z} ->
  {owner, child, root : name} -> {moving : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert root Root moving) tape) -> {k : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) k) ->
  {0 prior : DGamma.CP3.AvailabilityTrace name key world error value (beforeActionOccurrence birth)} ->
  (run : WholeRelocation owner child root moving birth cut prior) ->
  (oldTrail : DGamma.CP3.AvailabilityTrace name key world error value tape) ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  (FocusedScan ne ke oldTrail root moving (k + 5), FocusedScan ne ke (wholeAvailability run) root moving k)
observeWholeScans {root} {moving} birth {k} cut run oldTrail ne ke =
  (observeFocusedScan ne ke root moving (k + 5) oldTrail birth (oldRootOrdinal birth cut run),
   observeFocusedScan ne ke root moving k (wholeAvailability run)
     (DPair.fst (earlyRootSite birth cut run)) (DPair.snd (earlyRootSite birth cut run)))
