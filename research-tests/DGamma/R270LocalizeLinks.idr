module DGamma.R270LocalizeLinks

import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R239PhysicalTail
import DGamma.R264BundleReadback
import DGamma.R264ControlRow
import DGamma.R264LocatedHead
import DGamma.R264RegistrationRow
import DGamma.R267BirthLedger
import DGamma.R267BundleCells
import DGamma.R267BundlePhases
import DGamma.R267ImageOrdinals
import DGamma.R267LinkReport
import DGamma.R267MappedCell
import DGamma.R267SelectLedgerBirth
import DGamma.R268ImageRibbon
import DGamma.R268RibbonFromMapped
import DGamma.R270LedgerInWindow
import DGamma.R270LocalRibbon
import DGamma.R270OrderLocalControl
import DGamma.R270SelectLocalBirth
import DGamma.R270WindowLinks

%default total
%unbound_implicits off

||| Walk the actual R267 phase list with its generation links. At each
||| control, use the same earlier slot to recover its local birth witness.
public export
0 r270LocalizeLinks : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd, start, end, windowStart, windowEnd, first, boundary : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {owner : name} -> {core : Transitions first boundary} -> {prior : List name} -> {tape : Transitions start end} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} ->
  {front : Transitions initial start} -> {0 readback : R264BundleReadback nameEq keyEq owner core prior tape} ->
  {cells : R267BundleCells chain front readback} ->
  (windowFront : Transitions initial windowStart) -> (window : Transitions windowStart windowEnd) ->
  (ledger : R267BirthLedger chain prior) -> (phases : R267BundlePhases cells) ->
  R270LedgerInWindow windowFront window ledger -> R267LinkReport ledger phases ->
  R270LocalRibbon windowFront window (r268RibbonFromMapped cells) -> R270WindowLinks windowFront window ledger phases
r270LocalizeLinks windowFront window ledger R267PhasesEnd locations () () = ()
r270LocalizeLinks windowFront window ledger (R267PhasesBirth {root} {component} {mapped} phase later) locations links (local, tail) =
  (local, r270LocalizeLinks windowFront window (R267LedgerBorn {root} component (mappedHit mapped) phase ledger) later
    (local, locations) links tail)
r270LocalizeLinks windowFront window ledger (R267PhasesControl {member} phase later) locations (link, links) (local, tail) =
  (r270OrderLocalControl windowFront window link (r270SelectLocalBirth windowFront window ledger member locations) local,
   r270LocalizeLinks windowFront window ledger later locations links tail)
