module DGamma.R267ReadBundlePhases

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R264BundleReadback
import DGamma.R264ControlRow
import DGamma.R264LocatedHead
import DGamma.R264RegistrationRow
import DGamma.R267BundleCells
import DGamma.R267BundlePhases
import DGamma.R267MappedCell
import DGamma.R267ReadBirthPhases
import DGamma.R267ReadControlPhases
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Re-read each native phase on the original and returned tapes. This
||| pass neither decides ordering nor assumes that names identify births.
public export
0 r267ReadBundlePhases :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd, first, boundary, start, end : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {owner : name} -> {core : Transitions first boundary} -> {prior : List name} -> {tape : Transitions start end} ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq target ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  {front : Transitions initial start} -> {0 readback : R264BundleReadback nameEq keyEq owner core prior tape} ->
  (cells : R267BundleCells chain front readback) -> R267BundlePhases cells
r267ReadBundlePhases chain oldBundle newBundle unique R267CellsEnd = R267PhasesEnd
r267ReadBundlePhases chain oldBundle newBundle unique
    (R267CellsBirth {front} {edge} {rest} {root} {component} {row} {reason} {later} mapped tail) =
  R267PhasesBirth {front} {edge} {rest} {row} {reason} {later} {mapped} {tail}
    (r267ReadBirthPhases chain oldBundle newBundle unique root component (mappedHit mapped))
    (r267ReadBundlePhases chain oldBundle newBundle unique tail)
r267ReadBundlePhases chain oldBundle newBundle unique
    (R267CellsControl {front} {edge} {rest} {root} {control} {member} {row} {later} mapped tail) =
  R267PhasesControl {front} {edge} {rest} {control} {member} {row} {later} {mapped} {tail}
    (r267ReadControlPhases chain oldBundle newBundle unique root control mapped
      (controlFiber row) (controlLookup row) (controlParent row))
    (r267ReadBundlePhases chain oldBundle newBundle unique tail)
