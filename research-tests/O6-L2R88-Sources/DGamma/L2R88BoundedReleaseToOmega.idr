module DGamma.L2R88BoundedReleaseToOmega

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R6ForcedScan
import DGamma.L2R7CatalogBirth
import DGamma.L2R7PlacedCoverage
import DGamma.L2R9OrdinalScan
import DGamma.L2R23GroupRanks
import DGamma.L2R23SelectedPhase
import DGamma.L2R72ReadReleaseWindow
import DGamma.L2R88OccurrenceEmitsOrdinal

%default total
%unbound_implicits off

||| Decode the bounded hit on this very tape into its literal occurrence,
||| then re-emit its ordinal in R9. The original seed bound keeps the hit
||| in the scanner's filtered omega list; no list equality is asserted.
export
0 boundedReleaseToOmega : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, final : SystemState name key value world error} -> {run : Transitions first final} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (comp : Component key value world error) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run) ->
  (bound, slot : Nat) -> (0 hit : Elem slot (scanReleaseOrdinals ne ke comp 0 bound base)) ->
  (LT slot (transitionCount run), Elem slot (filter (\n => n < bound) (releaseOrdinalScan ne ke comp base)))
boundedReleaseToOmega {run} ne ke comp base bound slot hit =
  case readReleaseWindow ne ke comp 0 bound run slot
      (replace {p = Elem slot} (releaseScanFromWindow ne ke comp 0 bound base) hit) of
    (label ** event ** (atSlot, early, accepts)) =>
      (replace {p = \n => LT n (transitionCount run)} (sym atSlot) (locatedBirthBound event),
       replace {p = \n => Elem n (filter (\k => k < bound) (releaseOrdinalScan ne ke comp base))} (sym atSlot)
         (filterMemberObserved (\n => n < bound) (locatedActionOrdinal event)
           (occurrenceEmitsOrdinal ne ke comp base event accepts) True
           (fst (rankComparison (locatedActionOrdinal event) bound) early) Refl))
