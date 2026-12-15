module DGamma.R267ReadControlPhases

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R246ControlBirthReadback
import DGamma.R246ControlScannerBilateral
import DGamma.R246ReadBackControl
import DGamma.R247BilateralControlPhases
import DGamma.R267ControlPhases
import DGamma.R267ControlRootParents
import DGamma.R267MappedCell
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the pointed source row only to identify the Root parent role.
||| Both scanner lookups and both mutable phases are independently read.
public export
0 r267ReadControlPhases : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd, start, end : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} -> {segment : Transitions start end} ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq target ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  {at : Nat} -> {action : Action name key value world error} -> {local : LocatedActionOccurrence action segment} ->
  (root : name) -> (control : O19LocalControl root action) -> (mapped : R267MappedCell chain at local) ->
  (native : Fiber name key value world error) -> lookupFiber @{nameEq} root (registry (actionBeforeState local)) = Just native ->
  fiberParent native = Root -> R267ControlPhases chain control (mappedHit mapped)
r267ReadControlPhases {name} {key} {world} {error} {value} {protocol} {nameEq} {keyEq}
    chain oldBundle newBundle unique root control mapped native found parent =
  certify (r246ReadBackControl protocol nameEq keyEq chain oldBundle newBundle unique root control (mappedHit mapped))
  where
    0 certify : R246ControlBirthReadback name key world error value nameEq (finiteDerivationOccurrenceCorrespondence chain)
      root (mappedHit mapped) -> R267ControlPhases chain control (mappedHit mapped)
    certify rows = case r267ControlRootParents root mapped native found parent rows of
      (_, oldParent, newParent) =>
        case r247BilateralControlPhases nameEq keyEq (finiteDerivationOccurrenceCorrespondence chain)
            (replayAligned oldBundle) (replayAligned newBundle) root control (mappedHit mapped) rows of
          (oldPhase, newPhase) => case r246ControlScannerBilateral protocol nameEq keyEq chain oldBundle newBundle unique
              root (mappedHit mapped) rows of
            (oldStamp ** newStamp ** (oldScan, newScan, forward, backward)) =>
              MkR267ControlPhases rows oldParent newParent oldPhase newPhase oldStamp newStamp oldScan newScan forward backward
