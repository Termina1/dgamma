module DGamma.L2R60PhaseNativeLifeMotion

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.L2R30RoutedReleaseEpisode
import DGamma.L2R35LeafSuffix
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R42Normalize
import DGamma.L2R44CanonicalRun
import DGamma.L2R59ReturnedRosterPhases
import DGamma.L2R60LifeOrdersKeepExternal
import DGamma.L2R60LifeMoveAnchors
import DGamma.L2R60CheckedPhasedLifeMotion

import Data.List.Elem
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R6Anchors
import DGamma.L2R6Phase
import DGamma.L2R26WordBirth

%default total
%unbound_implicits off

||| Once both native continuations have really run and their endpoints
||| agree, preserve all forced phases from the common canonical prefix.
||| Takes the checked endpoints and their comparison, not any target phase
||| premise or catalog equality.
export
0 phaseNativeLifeMotion : {nameKey, world, error : Type} -> {value : nameKey -> Type} ->
  {ne : DecEq Nat} -> {ke : DecEq nameKey} -> {owner, seed : Nat} -> {comp : Component nameKey value world error} ->
  {ambient : world} -> {source : Registry Nat nameKey value world error} ->
  {roots : List (Nat, Component nameKey value world error)} ->
  {initial, sourceEnd : SystemState Nat nameKey value world error} -> {before : List Nat} ->
  {stem : OpenBeforeSiblingReleases Nat nameKey world error value ne ke owner initial (MkSystemState ambient source)} ->
  (input : ReadyReleaseSource ne ke owner seed comp {ambient} {source} {roots} {initial} stem before sourceEnd) ->
  (actual : CanonicalReleaseReturn input) -> {0 oldEnd, newEnd : SystemState Nat nameKey value world error} ->
  {0 oldRoster, newRoster : List Nat} ->
  (old : EmptyLeafLife ne ke oldRoster (canonicalDestination input actual) oldEnd) ->
  (new : EmptyLeafLife ne ke newRoster (canonicalDestination input actual) newEnd) ->
  (0 sameReached : runtimeSnapshot oldEnd = runtimeSnapshot newEnd) ->
  CheckedPhasedLifeMotion ne ke (canonicalWhole input actual) old new
phaseNativeLifeMotion {ne} {ke} {comp} input actual old new reached = MkCheckedPhasedLifeMotion
  (sameExternalAppendSpike ne (sameExternalOrchestrationReflexiveSpike ne (canonicalWhole input actual)) (lifeOrdersKeepExternal ne ke old new))
  reached (lifeMoveAnchors ne ke comp (canonicalWhole input actual) old new)
  (returnedRosterForcedPhases input actual old) (returnedRosterForcedPhases input actual new)
