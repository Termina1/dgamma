module DGamma.R271ReadEarlierReasons

import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R239PhysicalTail
import DGamma.R264BundleReadback
import DGamma.R264ControlRow
import DGamma.R264LocatedHead
import DGamma.R264RegistrationRow
import DGamma.R267BirthLedger
import DGamma.R267BundleCells
import DGamma.R267BundlePhases
import DGamma.R267ImageOrdinals
import DGamma.R267MappedCell
import DGamma.R268ImageRibbon
import DGamma.R268RibbonFromMapped
import DGamma.R270LedgerInWindow
import DGamma.R270WindowLinks
import DGamma.R271AdvanceLedgerBefore
import DGamma.R271EarlierReasons
import DGamma.R271LedgerBefore
import DGamma.R271ReadEarlierReasonAt
import DGamma.R271RibbonSlots

%default total
%unbound_implicits off

||| Follow the real successor slots. A birth stores its exact local hit
||| and its strict bound for the next slot; a control stores neither.
public export
0 r271ReadEarlierReasons : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd, start, end, windowStart, windowEnd, first, boundary : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {owner : name} -> {core : Transitions first boundary} -> {prior : List name} -> {tape : Transitions start end} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} ->
  {front : Transitions initial start} -> {0 readback : R264BundleReadback nameEq keyEq owner core prior tape} ->
  {cells : R267BundleCells chain front readback} ->
  (windowFront : Transitions initial windowStart) -> (window : Transitions windowStart windowEnd) ->
  (at : Nat) -> (ledger : R267BirthLedger chain prior) -> (phases : R267BundlePhases cells) ->
  R270LedgerInWindow windowFront window ledger -> R271LedgerBefore at ledger ->
  R271RibbonSlots at (r268RibbonFromMapped cells) ->
  (links : R270WindowLinks windowFront window ledger phases) -> R271EarlierReasons windowFront window ledger phases links
r271ReadEarlierReasons windowFront window at ledger R267PhasesEnd _ _ () _ = ()
r271ReadEarlierReasons windowFront window at ledger (R267PhasesBirth {root} {component} {reason} {mapped} phase later)
    locations bounds (slot, slots) (birth, links) =
  (r271ReadEarlierReasonAt windowFront window ledger locations birth
    (replace {p = \n => R271LedgerBefore n ledger} (sym slot) bounds) reason,
   r271ReadEarlierReasons windowFront window (S at) (R267LedgerBorn {root} component (mappedHit mapped) phase ledger) later
    (birth, locations)
    (replace {p = \n => LT n (S at)} (sym slot) reflexive, r271AdvanceLedgerBefore at ledger bounds) slots links)
r271ReadEarlierReasons windowFront window at ledger (R267PhasesControl _ later) locations bounds (_, slots) (_, links) =
  r271ReadEarlierReasons windowFront window (S at) ledger later locations (r271AdvanceLedgerBefore at ledger bounds) slots links
