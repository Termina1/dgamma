module DGamma.R270WindowLinks

import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R264BundleReadback
import DGamma.R267BirthLedger
import DGamma.R267BundleCells
import DGamma.R267BundlePhases
import DGamma.R267MappedCell
import DGamma.R267SelectLedgerBirth
import DGamma.R269LocalHit
import DGamma.R270ControlInWindow

%default total
%unbound_implicits off

||| Ordered control provenance on one actual target segment, for each
||| control in the same R267 phase traversal. Births alone grow the ledger.
public export
0 R270WindowLinks : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd, start, end, windowStart, windowEnd, first, boundary : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {owner : name} -> {core : Transitions first boundary} -> {prior : List name} -> {tape : Transitions start end} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} ->
  {front : Transitions initial start} -> {0 readback : R264BundleReadback nameEq keyEq owner core prior tape} ->
  {cells : R267BundleCells chain front readback} ->
  (windowFront : Transitions initial windowStart) -> (window : Transitions windowStart windowEnd) ->
  R267BirthLedger chain prior -> R267BundlePhases cells -> Type
R270WindowLinks windowFront window ledger R267PhasesEnd = Unit
R270WindowLinks windowFront window ledger (R267PhasesBirth {root} {component} {mapped} phase later) =
  (R269LocalHit windowFront window (mappedHit mapped),
   R270WindowLinks windowFront window (R267LedgerBorn {root} component (mappedHit mapped) phase ledger) later)
R270WindowLinks windowFront window ledger (R267PhasesControl {member} phase later) =
  (R270ControlInWindow windowFront window phase (DPair.snd (r267SelectLedgerBirth ledger member)),
   R270WindowLinks windowFront window ledger later)
