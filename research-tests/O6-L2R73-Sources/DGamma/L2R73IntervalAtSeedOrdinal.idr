module DGamma.L2R73IntervalAtSeedOrdinal

import Builtin
import Prelude.Types
import Prelude.Basics
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R10PhaseScan
import DGamma.L2R3Attached
import DGamma.L2R73LocalizeSeedInterval
import DGamma.L2R17PhaseInterval
import DGamma.L2R73SeedPhysicalRead
import DGamma.L2R73SeedReleaseHistory
import DGamma.L2R72NativeActionRead
import DGamma.L2R73AcceptedAnchorSeed
import Data.List
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Reindex only the global release ordinal to pred of the selected
||| anchor. Preserve the three equalities to the actual physical release.
export
0 intervalAtSeedOrdinal : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {run : Transitions first last} ->
  (ne : DecEq name) -> {ke : DecEq key} ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run) ->
  {entry : RootCatalogEntry name key world error value} ->
  {pack : AcceptedAnchorSeed ne ke trail entry} -> {seen : SeedPhysicalRead pack} ->
  (history : SeedReleaseHistory seen) ->
  (interval : NativePhaseInterval name key world error value ne (releaseActor history)
    (catalogComponent (seedEntry pack)) run (pred (anchorCut pack)) **
    (releasedChild (intervalRelease interval) = releasedChild (nativeSeedRelease history),
     actionBeforeState (releaseOccurrence (intervalRelease interval)) = actionBeforeState (releaseOccurrence (nativeSeedRelease history)),
     actionAfterState (releaseOccurrence (intervalRelease interval)) = actionAfterState (releaseOccurrence (nativeSeedRelease history))))
intervalAtSeedOrdinal {name} {key} {world} {error} {value} {run} ne trail {pack} history =
  replace {p = \slot =>
    (interval : NativePhaseInterval name key world error value ne (releaseActor history)
      (catalogComponent (seedEntry pack)) run slot **
      (releasedChild (intervalRelease interval) = releasedChild (nativeSeedRelease history),
       actionBeforeState (releaseOccurrence (intervalRelease interval)) = actionBeforeState (releaseOccurrence (nativeSeedRelease history)),
       actionAfterState (releaseOccurrence (intervalRelease interval)) = actionAfterState (releaseOccurrence (nativeSeedRelease history))))}
    (exactSelectedOrdinal history) (localizeSeedInterval ne trail history)
