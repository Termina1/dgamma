module DGamma.L2R69LocatedRootRow

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R26WordBirth
import DGamma.L2R4OrdinalObservation
import DGamma.L2R5RootCatalog

%default total
%unbound_implicits off

||| Read the ordinal and the intact insertion from the very occurrence
||| supplied by the caller, on its own native tape.
export
0 locatedRootRow : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {run : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert root Root component) run) ->
  RootCatalogContains name key world error value (scanRootCatalog 0 (nativeTrailOfChain run))
    (locatedActionOrdinal birth) (OInsert root Root component)
locatedRootRow {run} {root} {component} birth = scanRootLookupComplete 0 (nativeTrailOfChain run)
  (locatedActionOrdinal birth) root component (occurrenceObserved birth)
