module DGamma.R270NativePhases

import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R246ControlBirthReadback
import DGamma.R247ControlPhase
import DGamma.R264BundleReadback
import DGamma.R267BirthLedger
import DGamma.R267BundleCells
import DGamma.R267BundlePhases
import DGamma.R267ControlPhases
import DGamma.R267MappedCell
import DGamma.R267SelectLedgerBirth
import DGamma.R269LocalHit
import DGamma.R270ControlInWindow
import DGamma.R270WindowLinks

%default total
%unbound_implicits off

||| Native Retire/Remove phase for every linked local control. The
||| projection uses the localized transition's own before/after and tag.
public export
0 R270NativePhases : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd, start, end, windowStart, windowEnd, first, boundary : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {owner : name} -> {core : Transitions first boundary} -> {prior : List name} -> {tape : Transitions start end} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} ->
  {front : Transitions initial start} -> {0 readback : R264BundleReadback nameEq keyEq owner core prior tape} ->
  {cells : R267BundleCells chain front readback} ->
  (windowFront : Transitions initial windowStart) -> (window : Transitions windowStart windowEnd) ->
  (ledger : R267BirthLedger chain prior) -> (phases : R267BundlePhases cells) ->
  R270WindowLinks windowFront window ledger phases -> Type
R270NativePhases windowFront window ledger R267PhasesEnd _ = Unit
R270NativePhases windowFront window ledger (R267PhasesBirth {root} {component} {mapped} phase later) (_, links) =
  R270NativePhases windowFront window (R267LedgerBorn {root} component (mappedHit mapped) phase ledger) later links
R270NativePhases {nameEq} windowFront window ledger (R267PhasesControl {control} phase later) (seen, links) =
  (R247ControlPhase nameEq control (actionBeforeState (localHit (controlInWindow seen)))
     (actionAfterState (localHit (controlInWindow seen))) (transitionTag (locatedTransition (localHit (controlInWindow seen))))
     (controlNewRow (controlRowsAtCuts phase)),
   R270NativePhases windowFront window ledger later links)
