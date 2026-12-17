module DGamma.R269SelectedReleaseCheck

import Data.List
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R264BundleReadback
import DGamma.R264FirstBundleRoot
import DGamma.R264LocatedHead
import DGamma.R264RegistrationRow
import DGamma.R266BundleReleaseFor
import DGamma.R266ReleaseOccurrence
import DGamma.R266ReturnedRelease
import DGamma.R267BundleCells
import DGamma.R267MappedCell
import DGamma.R267OpenFirstBundle
import DGamma.R268NativeCut
import DGamma.R269ReleaseBirthGuards
import DGamma.R269ReleasePartition

%default total
%unbound_implicits off

||| On a nonempty bundle, couple the exact first R267 mapped birth and
||| the exact independently mapped R266 release; neither can be replaced
||| by another matching label. Empty bundles still have no such check.
public export
0 R269SelectedReleaseCheck : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd, first, bound, end : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {owner : name} -> {core : Transitions first bound} -> {bundle : Transitions bound end} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} ->
  (front : Transitions initial first) -> (firstRoot : R264FirstBundleRoot nameEq keyEq owner core bundle) ->
  R267BundleCells chain (appendTransitions front core) (r267OpenFirstBundle firstRoot) ->
  {at, width : Nat} -> (before : R268NativeCut target at) -> (afterRoot : R268NativeCut target (S at)) ->
  R268NativeCut (cutBack afterRoot) width -> R266BundleReleaseFor firstRoot chain (transitionCount front) -> Type
R269SelectedReleaseCheck front R264NoBundleRoot R267CellsEnd before afterRoot ownerRead _ = Unit
R269SelectedReleaseCheck front (R264FirstBundleRead _ _ _ release _ _) (R267CellsBirth head _) before afterRoot ownerRead (observed ** _) =
  (partition : R269ReleasePartition before afterRoot ownerRead (returnedRemove observed)
    (transitionCount front + locatedActionOrdinal (releaseOccurrence release)) **
    R269ReleaseBirthGuards observed (mappedHit head) partition)
