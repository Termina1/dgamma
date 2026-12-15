module DGamma.R271BuildOrderedImage

import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R239PhysicalTail
import DGamma.R246ControlBirthReadback
import DGamma.R262NativeWord
import DGamma.R264BundleReadback
import DGamma.R264ControlRow
import DGamma.R264LocatedHead
import DGamma.R264RegistrationRow
import DGamma.R267BirthLedger
import DGamma.R267BundleCells
import DGamma.R267BundlePhases
import DGamma.R267ControlPhases
import DGamma.R267ImageOrdinals
import DGamma.R267MappedCell
import DGamma.R268ImageRibbon
import DGamma.R268NativeCut
import DGamma.R268RibbonFromMapped
import DGamma.R268RibbonWord
import DGamma.R269LocalHit
import DGamma.R270WindowLinks
import DGamma.R271AdvanceImageSplit
import DGamma.R271ControlAtHead
import DGamma.R271EarlierReasonAt
import DGamma.R271EarlierReasons
import DGamma.R271KeyFitsAt
import DGamma.R271KeyReasonAt
import DGamma.R271KeyReasons
import DGamma.R271KeysFit
import DGamma.R271ReasonFromCuts
import DGamma.R271RibbonSlots

%default total
%unbound_implicits off

||| Interpret the original reasons on the reached image's exact native
||| edges. Control rows come from the reached cut at the mapped slot.
||| A key branch requires localization of that exact Remove in the
||| *native owner segment*, not the separately crossed prefix.
public export
0 r271BuildOrderedImage : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd, start, end, windowStart, windowEnd, first, boundary, here, stop : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {owner : name} -> {core : Transitions first boundary} -> {prior : List name} -> {tape : Transitions start end} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} ->
  {front : Transitions initial start} -> {0 readback : R264BundleReadback nameEq keyEq owner core prior tape} ->
  {cells : R267BundleCells chain front readback} ->
  (coreAt : Nat) -> {at, width : Nat} -> (before : R268NativeCut target at) -> (afterRoot : R268NativeCut target (S at)) ->
  (ownerRead : R268NativeCut (cutBack afterRoot) width) ->
  (windowFront : Transitions initial windowStart) -> (window : Transitions windowStart windowEnd) ->
  (passed : Transitions initial here) -> {remaining : Transitions here stop} -> (outside : Transitions stop targetEnd) ->
  appendTransitions passed (appendTransitions remaining outside) = target ->
  (ledger : R267BirthLedger chain prior) -> (phases : R267BundlePhases cells) ->
  R271RibbonSlots (transitionCount passed) (r268RibbonFromMapped cells) ->
  (links : R270WindowLinks windowFront window ledger phases) -> R271EarlierReasons windowFront window ledger phases links ->
  (keys : R271KeyReasons coreAt before afterRoot ownerRead cells) -> R271KeysFit coreAt before afterRoot ownerRead cells keys ->
  R262NativeWord remaining (r268RibbonWord (r268RibbonFromMapped cells)) ->
  OrderedForcedRootBundle nameEq owner (cutFront ownerRead) prior remaining
r271BuildOrderedImage coreAt before afterRoot ownerRead windowFront window passed outside split ledger R267PhasesEnd
    () _ _ _ _ R262NativeEnd = ForcedBundleEnd
r271BuildOrderedImage {chain} coreAt before afterRoot ownerRead windowFront window passed outside split ledger
    (R267PhasesBirth {root} {component} {reason} {mapped} {tail} phase later) (_, slots) (born, links)
    (earlier, reasons) (observed, keys) (fit, fits) (R262NativeStep edge rest exact _ nativeTail) =
  ForcedBundleInsert root component edge rest exact
    (r271ReasonFromCuts chain coreAt before afterRoot ownerRead windowFront window ledger born reason observed earlier fit)
    (r271BuildOrderedImage coreAt before afterRoot ownerRead windowFront window
      (appendTransitions passed (MoreTransitions edge NoTransitions)) outside (r271AdvanceImageSplit passed edge rest outside split)
      (R267LedgerBorn {root} component (mappedHit mapped) phase ledger) later
      (replace {p = \index => R271RibbonSlots index (r268RibbonFromMapped tail)}
        (sym (transitionPrefixLength passed edge)) slots) links reasons keys fits nativeTail)
r271BuildOrderedImage coreAt before afterRoot ownerRead windowFront window passed outside split ledger
    (R267PhasesControl {root} {control = LocalRetire} {member} {tail} phase later) (slot, slots) (_, links)
    reasons keys fits (R262NativeStep edge rest exact _ nativeTail) =
  ForcedBundleRetire root (controlNewRow (controlRowsAtCuts phase)) edge rest member
    (r271ControlAtHead passed edge rest outside split phase slot) (returnedControlRoot phase) exact
    (r271BuildOrderedImage coreAt before afterRoot ownerRead windowFront window
      (appendTransitions passed (MoreTransitions edge NoTransitions)) outside (r271AdvanceImageSplit passed edge rest outside split)
      ledger later (replace {p = \index => R271RibbonSlots index (r268RibbonFromMapped tail)}
        (sym (transitionPrefixLength passed edge)) slots) links reasons keys fits nativeTail)
r271BuildOrderedImage coreAt before afterRoot ownerRead windowFront window passed outside split ledger
    (R267PhasesControl {root} {control = LocalRemove} {member} {tail} phase later) (slot, slots) (_, links)
    reasons keys fits (R262NativeStep edge rest exact _ nativeTail) =
  ForcedBundleRemove root (controlNewRow (controlRowsAtCuts phase)) edge rest member
    (r271ControlAtHead passed edge rest outside split phase slot) (returnedControlRoot phase) exact
    (r271BuildOrderedImage coreAt before afterRoot ownerRead windowFront window
      (appendTransitions passed (MoreTransitions edge NoTransitions)) outside (r271AdvanceImageSplit passed edge rest outside split)
      ledger later (replace {p = \index => R271RibbonSlots index (r268RibbonFromMapped tail)}
        (sym (transitionPrefixLength passed edge)) slots) links reasons keys fits nativeTail)
