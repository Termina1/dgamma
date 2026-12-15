module DGamma.R271EarlierReasons

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R264BundleReadback
import DGamma.R267BirthLedger
import DGamma.R267BundleCells
import DGamma.R267BundlePhases
import DGamma.R267MappedCell
import DGamma.R270WindowLinks
import DGamma.R271EarlierReasonAt

%default total
%unbound_implicits off

||| One earlier-root witness per actual birth reason in the R264/R267
||| spine. Controls neither create reasons nor change the birth ledger.
public export
0 R271EarlierReasons : {name, key, world, error : Type} -> {value : key -> Type} ->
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
R271EarlierReasons windowFront window ledger R267PhasesEnd _ = Unit
R271EarlierReasons windowFront window ledger (R267PhasesBirth {root} {component} {reason} {mapped} phase later) (birth, links) =
  (R271EarlierReasonAt windowFront window ledger birth reason,
   R271EarlierReasons windowFront window (R267LedgerBorn {root} component (mappedHit mapped) phase ledger) later links)
R271EarlierReasons windowFront window ledger (R267PhasesControl _ later) (_, links) =
  R271EarlierReasons windowFront window ledger later links
