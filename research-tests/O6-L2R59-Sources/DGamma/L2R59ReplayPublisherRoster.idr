module DGamma.L2R59ReplayPublisherRoster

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

%default total
%unbound_implicits off

||| Drive a supplied checked original continuation across the native
||| returned release normalization. Only the original suffix is supplied;
||| the target suffix and its reached snapshot are calculated by native replay.
||| The literal successful call for a particular input is separate evidence.
export
0 replayPublisherRosterToReturn : {key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq Nat} -> {ke : DecEq key} -> {owner, seed : Nat} -> {comp : Component key value world error} ->
  {ambient : world} -> {source : Registry Nat key value world error} -> {roots : List (Nat, Component key value world error)} ->
  {initial, oldEnd : SystemState Nat key value world error} -> {before : List Nat} ->
  {stem : OpenBeforeSiblingReleases Nat key world error value ne ke owner initial (MkSystemState ambient source)} ->
  (input : ReadyReleaseSource ne ke owner seed comp {ambient} {source} {roots} {initial} stem before oldEnd) ->
  (actual : CanonicalReleaseReturn input) -> {0 oldFinal : SystemState Nat key value world error} -> {0 roster : List Nat} ->
  (oldLife : EmptyLeafLife ne ke roster oldEnd oldFinal) ->
  (reached : EmptyLeafReplay ne ke roster (canonicalDestination input actual) oldFinal **
    SameExternalOrchestration ne
      (appendTransitions (appendTransitions (ownerRosterTape stem) (releaseRouteTrace (sourceRoute input)))
        (leafLifeTrace ne ke oldLife))
      (appendTransitions (canonicalWhole input actual) (leafLifeTrace ne ke (checkedLeafReplay reached))))
replayPublisherRosterToReturn {ne} {ke} {stem} input (actor ** actual) oldLife =
  replayLifeAfterRelease ne ke (appendTransitions (ownerRosterTape stem) (releaseRouteTrace (sourceRoute input)))
    (canonicalWhole input (actor ** actual))
    (fst (normalizedObservations actual)) (snd (normalizedObservations actual))
    (reachedReleaseValid ne ke (reorderedRoute (nativeReturn actual)) (sourceValid input)) oldLife
