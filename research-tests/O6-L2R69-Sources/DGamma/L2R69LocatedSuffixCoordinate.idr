module DGamma.L2R69LocatedSuffixCoordinate

import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R18ReleaseInterval
import DGamma.L2R32PhysicalCuts
import Data.DPair
import Data.Nat

%default total
%unbound_implicits off

||| Absolute and local coordinates over an actual typed append. The
||| result retains the same source, transition, and both decompositions.
export
0 locatedSuffixCoordinate : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, pivot, final : SystemState name key value world error} ->
  (past : Transitions initial pivot) -> (tail : Transitions pivot final) ->
  {action : Action name key value world error} ->
  (occ : LocatedActionOccurrence action (appendTransitions past tail)) ->
  (0 afterCut : LTE (transitionCount past) (locatedActionOrdinal occ)) ->
  (site : NativeSuffixLocation name key world error value past tail occ **
    locatedActionOrdinal occ = transitionCount past + transitionCount (between site))
locatedSuffixCoordinate past tail occ afterCut =
  case nativeLocationInSuffix past tail occ afterCut of
    MkNativeSuffixLocation part exact split =>
      (MkNativeSuffixLocation part exact split **
        trans (sym (cong transitionCount exact)) (releaseAppendCount past part))
