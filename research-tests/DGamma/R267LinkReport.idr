module DGamma.R267LinkReport

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R264BundleReadback
import DGamma.R267BirthLedger
import DGamma.R267BundleCells
import DGamma.R267BundlePhases
import DGamma.R267ControlLink
import DGamma.R267MappedCell
import DGamma.R267SelectLedgerBirth
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Only a checked mapped birth grows the ledger. A control consumes no
||| new history and requires a link to the exact earlier slot it selects.
public export
0 R267LinkReport :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd, first, boundary, start, end : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {owner : name} -> {core : Transitions first boundary} -> {prior : List name} -> {tape : Transitions start end} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} ->
  {front : Transitions initial start} -> {0 readback : R264BundleReadback nameEq keyEq owner core prior tape} ->
  {cells : R267BundleCells chain front readback} -> R267BirthLedger chain prior -> R267BundlePhases cells -> Type
R267LinkReport ledger R267PhasesEnd = Unit
R267LinkReport ledger (R267PhasesBirth {root} {component} {mapped} phase later) =
  R267LinkReport (R267LedgerBorn {root} component (mappedHit mapped) phase ledger) later
R267LinkReport ledger (R267PhasesControl {member} phase later) =
  (R267ControlLink phase (DPair.snd (r267SelectLedgerBirth ledger member)), R267LinkReport ledger later)
