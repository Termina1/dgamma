module DGamma.L2R60CanonicalReplayPhysicalCuts

import Data.DPair
import Data.List
import Data.List.Elem
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R6Phase
import DGamma.L2R26WordBirth
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RoutedReleaseEpisode
import DGamma.L2R35LeafSuffix
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R42Normalize
import DGamma.L2R44CanonicalRun
import DGamma.L2R59PhasedCanonicalReplay
import DGamma.L2R60PhysicalLifeCut
import DGamma.L2R60LocatePhysicalLifeCut
import DGamma.L2R60PrependPhysicalLifeCut

%default total
%unbound_implicits off

||| On the established checked canonical release/replay class, locate all
||| physical lifecycle pairs in both tapes of the very same native replay.
||| The target suffix, literal external agreement, reached snapshot and
||| every target forced phase are produced together by the actual replay.
export
0 canonicalReplayPhysicalCuts : {key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq Nat} -> {ke : DecEq key} -> {owner, seed : Nat} -> {comp : Component key value world error} ->
  {ambient : world} -> {source : Registry Nat key value world error} -> {roots : List (Nat, Component key value world error)} ->
  {initial, sourceEnd : SystemState Nat key value world error} -> {before : List Nat} ->
  {stem : OpenBeforeSiblingReleases Nat key world error value ne ke owner initial (MkSystemState ambient source)} ->
  (input : ReadyReleaseSource ne ke owner seed comp {ambient} {source} {roots} {initial} stem before sourceEnd) ->
  (actual : CanonicalReleaseReturn input) -> {0 oldEnd : SystemState Nat key value world error} -> {0 roster : List Nat} ->
  (old : EmptyLeafLife ne ke roster sourceEnd oldEnd) ->
  (new : EmptyLeafReplay ne ke roster (canonicalDestination input actual) oldEnd **
    (SameExternalOrchestration ne
      (appendTransitions (appendTransitions (ownerRosterTape stem) (releaseRouteTrace (sourceRoute input))) (leafLifeTrace ne ke old))
      (appendTransitions (canonicalWhole input actual) (leafLifeTrace ne ke (checkedLeafReplay new))),
     (entry : RootCatalogEntry Nat key world error value) ->
       (0 present : Elem entry (scanRootCatalog 0 (nativeTrailOfChain
         (appendTransitions (canonicalWhole input actual) (leafLifeTrace ne ke (checkedLeafReplay new)))))) ->
       (0 forced : ForcedOnTrace ne ke (nativeTrailOfChain
         (appendTransitions (canonicalWhole input actual) (leafLifeTrace ne ke (checkedLeafReplay new)))) (catalogOrdinal entry)) ->
       ForcedRootPhase Nat key world error value ne ke
         (nativeTrailOfChain (appendTransitions (canonicalWhole input actual) (leafLifeTrace ne ke (checkedLeafReplay new)))) entry,
     (actor : Nat) -> (0 at : Elem actor roster) ->
       (PhysicalLifeCut ne ke actor
         (appendTransitions (appendTransitions (ownerRosterTape stem) (releaseRouteTrace (sourceRoute input))) (leafLifeTrace ne ke old)),
        PhysicalLifeCut ne ke actor
         (appendTransitions (canonicalWhole input actual) (leafLifeTrace ne ke (checkedLeafReplay new))))))
canonicalReplayPhysicalCuts {ne} {ke} {stem} input actual old = case replayCanonicalRosterAndPhases input actual old of
  (new ** (inputs, phases)) => (new ** (inputs, phases, \actor, member =>
    (prependPhysicalLifeCut (appendTransitions (ownerRosterTape stem) (releaseRouteTrace (sourceRoute input)))
      (locatePhysicalLifeCut ne ke old member),
     prependPhysicalLifeCut (canonicalWhole input actual) (locatePhysicalLifeCut ne ke (checkedLeafReplay new) member))))
