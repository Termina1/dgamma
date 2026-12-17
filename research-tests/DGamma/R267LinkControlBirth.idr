module DGamma.R267LinkControlBirth

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP4DeletionGenerationScan
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R246ControlBirthReadback
import DGamma.R247ReachedRootLiveAtControl
import DGamma.R267ControlLink
import DGamma.R267ControlPhases
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Authenticate the selected native birth against the actual scanner
||| at each cut. Uniqueness is scoped to each tape; target uniqueness is
||| derived from the exact history, and is not an extra premise.
public export
0 r267LinkControlBirth : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq target ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  {root : name} -> {action : Action name key value world error} -> {control : O19LocalControl root action} ->
  {hit : LocatedActionOccurrence action target} -> (phases : R267ControlPhases chain control hit) ->
  {component : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert root Root component) target) -> R267ControlLink phases birth
r267LinkControlBirth {name} {key} {world} {error} {value} {protocol} {nameEq} {keyEq}
    chain oldBundle newBundle unique {root} {hit} phases birth =
  case r247ReachedRootLiveAtControl protocol nameEq keyEq oldBundle unique root
      (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) birth)
      (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) hit)
      (controlOldRow (controlRowsAtCuts phases)) (controlOldFound (controlRowsAtCuts phases))
      (controlOldBirth (controlRowsAtCuts phases)) of
    (sourceScan, sourceEarlier) => case r247ReachedRootLiveAtControl protocol nameEq keyEq newBundle
        (uniqueInsertionsAfterFiniteDerivation name key world error value protocol nameEq keyEq chain unique) root birth hit
        (controlNewRow (controlRowsAtCuts phases)) (controlNewFound (controlRowsAtCuts phases))
        (controlNewBirth (controlRowsAtCuts phases)) of
      (reachedScan, reachedEarlier) => MkR267ControlLink sourceScan reachedScan sourceEarlier reachedEarlier
        (justInjective (trans (sym (sourceControlCurrent phases)) sourceScan))
        (justInjective (trans (sym (returnedControlCurrent phases)) reachedScan))
