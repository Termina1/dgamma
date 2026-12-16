module DGamma.L2R60ReexecuteReturnedRoster

import Data.DPair
import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP4RuntimeBindings
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RoutedReleaseEpisode
import DGamma.L2R35LeafSuffix
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R42Normalize
import DGamma.L2R44CanonicalRun
import DGamma.L2R59ReachedReleaseValidity
import DGamma.L2R60CheckedPhasedLifeMotion
import DGamma.L2R60PhaseNativeLifeMotion

%default total
%unbound_implicits off

||| Actually re-execute the checked roster on the same returned cut. Both
||| complete forced-phase families and pre-suffix anchor equality are on
||| the exact old and recomputed tapes. This is same-order replay, not an
||| assertion that a lifecycle permutation is physically admissible.
export
0 reexecuteReturnedRoster : {key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq Nat} -> {ke : DecEq key} -> {owner, seed : Nat} -> {comp : Component key value world error} ->
  {ambient : world} -> {source : Registry Nat key value world error} ->
  {roots : List (Nat, Component key value world error)} ->
  {initial, sourceEnd : SystemState Nat key value world error} -> {before : List Nat} ->
  {stem : OpenBeforeSiblingReleases Nat key world error value ne ke owner initial (MkSystemState ambient source)} ->
  (input : ReadyReleaseSource ne ke owner seed comp {ambient} {source} {roots} {initial} stem before sourceEnd) ->
  (actual : CanonicalReleaseReturn input) -> {0 oldEnd : SystemState Nat key value world error} -> {0 roster : List Nat} ->
  (old : EmptyLeafLife ne ke roster (canonicalDestination input actual) oldEnd) ->
  (newEnd : SystemState Nat key value world error **
    replayed : EmptyLeafLife ne ke roster (canonicalDestination input actual) newEnd **
    CheckedPhasedLifeMotion ne ke (canonicalWhole input actual) old replayed)
reexecuteReturnedRoster {ne} {ke} input (anchor ** actual) old = case replayEmptyLeafLife ne ke old
  (canonicalDestination input (anchor ** actual)) Refl
  (reachedReleaseValid ne ke (reorderedRoute (nativeReturn actual)) (sourceValid input)) of
    MkEmptyLeafReplay end replayed exact => (end ** replayed ** phaseNativeLifeMotion input (anchor ** actual) old replayed (sym exact))
