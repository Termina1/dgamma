module DGamma.L2R71LicensedAttachedPlacement

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.L2R32NativeBarriers
import DGamma.L2R32ProductionCut
import DGamma.L2R71LicensedReleaseBarrier
import DGamma.L2R71ReleaseAtBirth

%default total
%unbound_implicits off

||| Post-restoration handoff for a proposed licensed birth. On the actual
||| reached birth, read openness and freshness from the real insert, derive
||| earliest placement from the exact licensed release, and retain rather
||| than infer CP3 ATTACH. No scanner evidence substitutes for either license.
export
0 licensedAttachedPlacement : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {run : Transitions first last} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (root : name) -> (comp : Component key value world error) ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) run) ->
  (0 actual : checkedApplyAction @{ne} @{ke} (OInsert root Root comp) (actionBeforeState birth) =
    Just (OInsertTag, actionAfterState birth)) ->
  (0 release : ReleaseAtBirth ne ke root comp birth) ->
  (0 attach : AttachedBundleOccurrence name key world error value ne ke run
    (OInsert root Root comp) (locatedActionOrdinal birth)) ->
  (EarliestAvailableRootBirth name key world error value ne ke run root comp birth,
   lookupFiber @{ne} {name} {key} {world} {error} {value} root (registry (actionBeforeState birth)) = Nothing,
   AttachedBundleOccurrence name key world error value ne ke run (OInsert root Root comp) (locatedActionOrdinal birth))
licensedAttachedPlacement ne ke root comp birth actual release attach =
  case nativeProductionRootGuard ne ke root comp (actionBeforeState birth) (actionAfterState birth) OInsertTag actual of
    (openHere, absent) => (earliestByImmediateBarrier ne ke birth openHere (licensedReleaseBarrier ne ke root comp birth release),
      absent, attach)
