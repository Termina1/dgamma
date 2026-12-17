module DGamma.L2R69LocatedSuffixRootRow

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R26WordBirth
import DGamma.L2R32PhysicalCuts
import DGamma.L2R4OrdinalObservation
import DGamma.L2R5RootCatalog
import DGamma.L2R69LocatedSuffixCoordinate
import Data.DPair
import Data.Nat

%default total
%unbound_implicits off

||| Classify a root on the suffix side of a genuine append. The row is
||| selected from that suffix's offset catalog and tied to the caller's
||| original occurrence, not reconstructed from an equal proof record.
export
0 locatedSuffixRootRow : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, pivot, final : SystemState name key value world error} ->
  (past : Transitions initial pivot) -> (tail : Transitions pivot final) ->
  {root : name} -> {component : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert root Root component) (appendTransitions past tail)) ->
  (0 afterCut : LTE (transitionCount past) (locatedActionOrdinal birth)) ->
  (site : NativeSuffixLocation name key world error value past tail birth **
    RootCatalogContains name key world error value
      (scanRootCatalog (transitionCount past) (nativeTrailOfChain tail))
      (locatedActionOrdinal birth) (OInsert root Root component))
locatedSuffixRootRow {name} {key} {world} {error} {value} past tail {root} {component} birth afterCut =
  case locatedSuffixCoordinate past tail birth afterCut of
    (MkNativeSuffixLocation local exact split ** coordinate) =>
      (MkNativeSuffixLocation local exact split ** replacement local split coordinate)
  where
    0 replacement : (local : Transitions pivot (actionBeforeState birth)) ->
      (0 split : appendTransitions local (MoreTransitions (locatedTransition birth) (afterActionOccurrence birth)) = tail) ->
      (0 coordinate : locatedActionOrdinal birth = transitionCount past + transitionCount local) ->
      RootCatalogContains name key world error value
        (scanRootCatalog (transitionCount past) (nativeTrailOfChain tail))
        (locatedActionOrdinal birth) (OInsert root Root component)
    replacement local split coordinate = replace
      {p = \n => RootCatalogContains name key world error value
        (scanRootCatalog (transitionCount past) (nativeTrailOfChain tail)) n (OInsert root Root component)}
      (sym coordinate) (scanRootLookupComplete (transitionCount past) (nativeTrailOfChain tail)
        (transitionCount local) root component (occurrenceObserved (MkLocatedActionOccurrence
          (actionBeforeState birth) (actionAfterState birth) local (locatedTransition birth)
          (afterActionOccurrence birth) (locatedAction birth) split)))
