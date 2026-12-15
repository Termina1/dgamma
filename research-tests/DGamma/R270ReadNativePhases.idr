module DGamma.R270ReadNativePhases

import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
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
import DGamma.R270NativePhases
import DGamma.R270ReadWindowControlPhase
import DGamma.R270WindowLinks

%default total
%unbound_implicits off

||| Reinvert every local control on the one aligned window. Births only
||| extend the ledger; neither branch changes the target segment.
public export
0 r270ReadNativePhases : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd, start, end, windowStart, windowEnd, first, boundary : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {owner : name} -> {core : Transitions first boundary} -> {prior : List name} -> {tape : Transitions start end} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} ->
  {front : Transitions initial start} -> {0 readback : R264BundleReadback nameEq keyEq owner core prior tape} ->
  {cells : R267BundleCells chain front readback} ->
  (windowFront : Transitions initial windowStart) -> (window : Transitions windowStart windowEnd) ->
  (ledger : R267BirthLedger chain prior) -> (phases : R267BundlePhases cells) ->
  AlignedTransitions name key world error value nameEq keyEq window ->
  (links : R270WindowLinks windowFront window ledger phases) -> R270NativePhases windowFront window ledger phases links
r270ReadNativePhases windowFront window ledger R267PhasesEnd aligned _ = ()
r270ReadNativePhases windowFront window ledger (R267PhasesBirth {root} {component} {mapped} phase later) aligned (_, links) =
  r270ReadNativePhases windowFront window (R267LedgerBorn {root} component (mappedHit mapped) phase ledger) later aligned links
r270ReadNativePhases windowFront window ledger (R267PhasesControl phase later) aligned (seen, links) =
  (snd (snd (r270ReadWindowControlPhase aligned phase seen)),
   r270ReadNativePhases windowFront window ledger later aligned links)
