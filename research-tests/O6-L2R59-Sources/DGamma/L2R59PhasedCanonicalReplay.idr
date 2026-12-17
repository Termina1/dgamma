module DGamma.L2R59PhasedCanonicalReplay

import Data.DPair
import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RoutedReleaseEpisode
import DGamma.L2R35LeafSuffix
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R42Normalize
import DGamma.L2R44CanonicalRun
import DGamma.L2R59ReplayLifeAfterRelease
import DGamma.L2R59ReachedReleaseValidity
import Data.List.Elem
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R6Phase
import DGamma.L2R26WordBirth
import DGamma.L2R59ReturnedRosterPhases
import DGamma.L2R59ReplayPublisherRoster

%default total
%unbound_implicits off

||| Produce a checked continuation, literal inputs, the reached snapshot
||| (inside EmptyLeafReplay), and all forced phases of the SAME replayed
||| target. The original continuation and indexed base return are inputs;
||| neither a target continuation nor a target phase family is assumed.
export
0 replayCanonicalRosterAndPhases : {key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq Nat} -> {ke : DecEq key} -> {owner, seed : Nat} -> {comp : Component key value world error} ->
  {ambient : world} -> {source : Registry Nat key value world error} -> {roots : List (Nat, Component key value world error)} ->
  {initial, oldEnd : SystemState Nat key value world error} -> {before : List Nat} ->
  {stem : OpenBeforeSiblingReleases Nat key world error value ne ke owner initial (MkSystemState ambient source)} ->
  (input : ReadyReleaseSource ne ke owner seed comp {ambient} {source} {roots} {initial} stem before oldEnd) ->
  (actual : CanonicalReleaseReturn input) -> {0 oldFinal : SystemState Nat key value world error} -> {0 roster : List Nat} ->
  (oldLife : EmptyLeafLife ne ke roster oldEnd oldFinal) ->
  (reached : EmptyLeafReplay ne ke roster (canonicalDestination input actual) oldFinal **
    (SameExternalOrchestration ne
      (appendTransitions (appendTransitions (ownerRosterTape stem) (releaseRouteTrace (sourceRoute input)))
        (leafLifeTrace ne ke oldLife))
      (appendTransitions (canonicalWhole input actual) (leafLifeTrace ne ke (checkedLeafReplay reached))),
     (entry : RootCatalogEntry Nat key world error value) ->
     (0 member : Elem entry (scanRootCatalog 0 (nativeTrailOfChain
       (appendTransitions (canonicalWhole input actual) (leafLifeTrace ne ke (checkedLeafReplay reached)))))) ->
     (0 forced : ForcedOnTrace ne ke (nativeTrailOfChain
       (appendTransitions (canonicalWhole input actual) (leafLifeTrace ne ke (checkedLeafReplay reached)))) (catalogOrdinal entry)) ->
     ForcedRootPhase Nat key world error value ne ke
       (nativeTrailOfChain (appendTransitions (canonicalWhole input actual) (leafLifeTrace ne ke (checkedLeafReplay reached)))) entry))
replayCanonicalRosterAndPhases input actual oldLife =
  case replayPublisherRosterToReturn input actual oldLife of
    (reached ** same) => (reached ** (same, returnedRosterForcedPhases input actual (checkedLeafReplay reached)))
