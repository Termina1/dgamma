module DGamma.L2R101RelocatedPhaseScan

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R10PhaseScan
import DGamma.L2R74QuietExtension
import DGamma.L2R88QuietPhaseScanFromPrefix
import DGamma.L2R101RelocatedPrefixPhases

%default total
%unbound_implicits off

||| Rebuild the reached all/any phase scan from its own attained prefix
||| guards. This is scanner acceptance, not calculus admission or ATTACH.
export
0 relocatedPhaseScan : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, mid, oldEnd, newEnd : SystemState name key value world error} ->
  {past : Transitions first mid} -> {old : Transitions first oldEnd} -> {new : Transitions first newEnd} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (root : name) -> (moving : Component key value world error) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value past) ->
  (left : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value old) ->
  (right : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value new) ->
  (0 oldQuiet : QuietExtension ne ke past old) -> (0 newQuiet : QuietExtension ne ke past new) ->
  (later : List (RootCatalogEntry name key world error value)) ->
  (0 oldSplit : scanRootCatalog 0 left = scanRootCatalog 0 base ++ MkRootCatalogEntry (transitionCount past + 5) root moving :: later) ->
  (0 newSplit : scanRootCatalog 0 right = scanRootCatalog 0 base ++ MkRootCatalogEntry (transitionCount past) root moving :: later) ->
  (0 accepted : phaseScanOk ne ke left = True) -> phaseScanOk ne ke right = True
relocatedPhaseScan ne ke root moving base left right oldQuiet newQuiet later oldSplit newSplit accepted =
  quietPhaseScanFromPrefix newQuiet base right
    (relocatedPrefixPhases ne ke root moving base left right oldQuiet later oldSplit newSplit accepted)
