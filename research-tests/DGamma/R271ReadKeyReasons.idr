module DGamma.R271ReadKeyReasons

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
import DGamma.R267BundleCells
import DGamma.R267ImageOrdinals
import DGamma.R267MappedCell
import DGamma.R268ImageRibbon
import DGamma.R268NativeCut
import DGamma.R268RibbonFromMapped
import DGamma.R271KeyReasonAt
import DGamma.R271KeyReasons
import DGamma.R271KeyReleaseAt
import DGamma.R271RibbonSlots

%default total
%unbound_implicits off

||| Thread the owner-end lower bound along every actual occupied slot.
||| Every KeyReleased call receives that birth's own source release.
public export
0 r271ReadKeyReasons : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd, first, boundary, start, end : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} ->
  {owner : name} -> {core : Transitions first boundary} -> {prior : List name} -> {tape : Transitions start end} ->
  {front : Transitions initial start} -> {0 readback : R264BundleReadback nameEq keyEq owner core prior tape} ->
  (coreAt : Nat) -> {at, width : Nat} -> (before : R268NativeCut target at) -> (afterRoot : R268NativeCut target (S at)) ->
  (ownerRead : R268NativeCut (cutBack afterRoot) width) ->
  ({root : name} -> {component : Component key value world error} ->
   (release : AttachedRelease name key world error value nameEq owner core component) ->
   (birth : LocatedActionOccurrence (OInsert root Root component) target) ->
   LTE (S at + transitionCount (cutFront ownerRead)) (locatedActionOrdinal birth) ->
   R271KeyReleaseAt {chain} release coreAt before afterRoot ownerRead birth) ->
  (cells : R267BundleCells chain front readback) -> (slot : Nat) ->
  LTE (S at + transitionCount (cutFront ownerRead)) slot -> R271RibbonSlots slot (r268RibbonFromMapped cells) ->
  R271KeyReasons coreAt before afterRoot ownerRead cells
r271ReadKeyReasons coreAt before afterRoot ownerRead read R267CellsEnd slot under () = ()
r271ReadKeyReasons {at} coreAt before afterRoot ownerRead read (R267CellsBirth {component} {reason} mapped later) slot under (exact, slots) =
  (readReason reason (replace {p = LTE (S at + transitionCount (cutFront ownerRead))} (sym exact) under),
   r271ReadKeyReasons coreAt before afterRoot ownerRead read later (S slot) (lteSuccRight under) slots)
  where
    0 readReason : (why : AttachedReason nameEq owner core prior component) ->
      LTE (S at + transitionCount (cutFront ownerRead)) (locatedActionOrdinal (mappedHit mapped)) ->
      R271KeyReasonAt chain coreAt before afterRoot ownerRead (mappedHit mapped) why
    readReason (KeyReleased release) lower = read release (mappedHit mapped) lower
    readReason (EarlierForcedRoot _) lower = ()
r271ReadKeyReasons coreAt before afterRoot ownerRead read (R267CellsControl _ later) slot under (_, slots) =
  r271ReadKeyReasons coreAt before afterRoot ownerRead read later (S slot) (lteSuccRight under) slots
