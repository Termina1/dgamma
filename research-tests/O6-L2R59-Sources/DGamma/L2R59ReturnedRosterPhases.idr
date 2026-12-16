module DGamma.L2R59ReturnedRosterPhases

import Data.DPair
import Data.List
import Data.List.Elem
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R6Phase
import DGamma.L2R26WordBirth
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RoutedReleaseEpisode
import DGamma.L2R32QuietReachedCapital
import DGamma.L2R35LeafSuffix
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R42Normalize
import DGamma.L2R44CanonicalRun
import DGamma.L2R59PhasesThroughLeafLife

%default total
%unbound_implicits off

||| Produce all forced phases of the actual returned route through any
||| checked Begin/Finish continuation (in particular the publisher roster).
||| The return itself supplies its checked whole base phase function;
||| neither a base phase assumption nor a phase-free suffix enumeration
||| substitutes for that function.
export
0 returnedRosterForcedPhases : {key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq Nat} -> {ke : DecEq key} -> {owner, seed : Nat} -> {comp : Component key value world error} ->
  {ambient : world} -> {source : Registry Nat key value world error} -> {roots : List (Nat, Component key value world error)} ->
  {initial, oldEnd : SystemState Nat key value world error} -> {before : List Nat} ->
  {stem : OpenBeforeSiblingReleases Nat key world error value ne ke owner initial (MkSystemState ambient source)} ->
  (input : ReadyReleaseSource ne ke owner seed comp {ambient} {source} {roots} {initial} stem before oldEnd) ->
  (actual : CanonicalReleaseReturn input) -> {0 reached : SystemState Nat key value world error} -> {0 roster : List Nat} ->
  (life : EmptyLeafLife ne ke roster (canonicalDestination input actual) reached) ->
  (entry : RootCatalogEntry Nat key world error value) ->
  (0 member : Elem entry (scanRootCatalog 0 (nativeTrailOfChain
    (appendTransitions (canonicalWhole input actual) (leafLifeTrace ne ke life))))) ->
  (0 forced : ForcedOnTrace ne ke (nativeTrailOfChain
    (appendTransitions (canonicalWhole input actual) (leafLifeTrace ne ke life))) (catalogOrdinal entry)) ->
  ForcedRootPhase Nat key world error value ne ke
    (nativeTrailOfChain (appendTransitions (canonicalWhole input actual) (leafLifeTrace ne ke life))) entry
returnedRosterForcedPhases {ne} {ke} {comp} input (actor ** actual) life =
  phasesThroughLeafLife ne ke comp (reachedTape (normalizedPhases actual)) life
    (reachedWholeForcedFamily (normalizedPhases actual))
