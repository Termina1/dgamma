module DGamma.R267BuildLinks

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R264BundleReadback
import DGamma.R267BirthLedger
import DGamma.R267BirthPhases
import DGamma.R267BundleCells
import DGamma.R267BundlePhases
import DGamma.R267ControlPhases
import DGamma.R267LinkControlBirth
import DGamma.R267LinkReport
import DGamma.R267MappedCell
import DGamma.R267SelectLedgerBirth
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Traverse the independently checked phase list. At a control the
||| selected earlier mapped birth must be the one actually live there.
public export
0 r267BuildLinks :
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
  {cells : R267BundleCells chain front readback} ->
  (ledger : R267BirthLedger chain prior) -> (phases : R267BundlePhases cells) -> R267LinkReport ledger phases
r267BuildLinks chain oldBundle newBundle unique ledger R267PhasesEnd = ()
r267BuildLinks chain oldBundle newBundle unique ledger (R267PhasesBirth {root} {component} {mapped} phase later) =
  r267BuildLinks chain oldBundle newBundle unique (R267LedgerBorn {root} component (mappedHit mapped) phase ledger) later
r267BuildLinks chain oldBundle newBundle unique ledger (R267PhasesControl {member} phase later) =
  (r267LinkControlBirth chain oldBundle newBundle unique phase (DPair.snd (r267SelectLedgerBirth ledger member)),
   r267BuildLinks chain oldBundle newBundle unique ledger later)
