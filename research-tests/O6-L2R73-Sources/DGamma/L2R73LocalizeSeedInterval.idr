module DGamma.L2R73LocalizeSeedInterval

import Builtin
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R10PhaseScan
import DGamma.L2R3Attached
import DGamma.L2R18HistoryCut
import DGamma.L2R18ReleaseInterval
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

||| Localize the exact release, at its own prefix/step/suffix split. R18
||| selects the owned history cut using the observed phaseReleaseCheck;
||| assembly then keeps the child's identity and both release endpoints.
export
0 localizeSeedInterval : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {run : Transitions first last} ->
  (ne : DecEq name) -> {ke : DecEq key} ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run) ->
  {entry : RootCatalogEntry name key world error value} ->
  {pack : AcceptedAnchorSeed ne ke trail entry} -> {seen : SeedPhysicalRead pack} ->
  (history : SeedReleaseHistory seen) ->
  (interval : NativePhaseInterval name key world error value ne (releaseActor history)
    (catalogComponent (seedEntry pack)) run (locatedActionOrdinal (releaseOccurrence (nativeSeedRelease history))) **
    (releasedChild (intervalRelease interval) = releasedChild (nativeSeedRelease history),
     actionBeforeState (releaseOccurrence (intervalRelease interval)) = actionBeforeState (releaseOccurrence (nativeSeedRelease history)),
     actionAfterState (releaseOccurrence (intervalRelease interval)) = actionAfterState (releaseOccurrence (nativeSeedRelease history))))
localizeSeedInterval ne trail {pack} history =
  assembleIntervalAtHistoryCut ne (releaseActor history) (catalogComponent (seedEntry pack)) (nativeSeedRelease history)
    (selectReleaseHistoryCut ne (releaseActor history)
      (beforeActionOccurrence (releaseOccurrence (nativeSeedRelease history)))
      (locatedTransition (releaseOccurrence (nativeSeedRelease history)))
      (afterActionOccurrence (releaseOccurrence (nativeSeedRelease history))) trail
      (actionOccurrenceDecomposition (releaseOccurrence (nativeSeedRelease history))) (earlierLifeAccepted history))
