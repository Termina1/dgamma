module DGamma.L2R73DecodeSeedHistory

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
import DGamma.L2R14PhaseSeed
import DGamma.L2R14PhaseOrigins
import DGamma.L2R15PhaseActor
import DGamma.L2R72DecodeNativeRelease
import DGamma.L2R73SeedReleaseHistory
import DGamma.L2R3Attached
import DGamma.L2R73SeedPhysicalRead
import DGamma.L2R72NativeActionRead
import DGamma.L2R73AcceptedAnchorSeed
import Data.List
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Feed the independently checked physical hit through the real Remove
||| decoder. Use the event at the release's own source to identify the
||| scanner's observed actor with the installed child's actual parent.
export
0 decodeSeedHistory : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {run : Transitions first last} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run) ->
  (entry : RootCatalogEntry name key world error value) ->
  (pack : AcceptedAnchorSeed ne ke trail entry) -> (seen : SeedPhysicalRead pack) -> SeedReleaseHistory seen
decodeSeedHistory {name} {key} {world} {error} {value} {run} ne ke trail entry pack seen =
  case decodeNativeRelease ne ke (catalogComponent (seedEntry pack))
    (readLabel (seedActionRead seen)) (readOccurrence (seedActionRead seen)) (seedOwnGuard seen) of
      (actor ** release ** exact) => align actor release (trans exact (readOrdinal (seedActionRead seen)))
  where
    0 align : (actor : name) ->
      (release : DGamma.L2R3Attached.AttachedRelease name key world error value ne actor run (catalogComponent (seedEntry pack))) ->
      (0 atSeed : locatedActionOrdinal (releaseOccurrence release) = pred (anchorCut pack)) -> SeedReleaseHistory seen
    align actor release atSeed = case phaseSeedActor ne ke trail entry (seedEntry pack) (anchorCut pack) (seedCheck pack) of
      (observed ** flag ** (event, accepted)) => MkSeedReleaseHistory actor release atSeed
        (phaseReleaseNativeOwner ne actor (catalogComponent (seedEntry pack)) release)
        (replace {p = \slot => phaseReleaseCheck ne actor 0 slot False (phaseEvents ne trail) = True}
          (sym atSeed) (replace {p = \owner => phaseReleaseCheck ne owner 0 (pred (anchorCut pack)) False (phaseEvents ne trail) = True}
            (phaseReleaseActorIdentity ne trail actor observed (catalogComponent (seedEntry pack)) release
              (pred (anchorCut pack)) flag atSeed event) accepted))
