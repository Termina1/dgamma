module DGamma.R267CertifyBundleCells

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R264BundleReadback
import DGamma.R267BirthLedger
import DGamma.R267BuildLinks
import DGamma.R267BundleCells
import DGamma.R267BundleOrder
import DGamma.R267BundlePhases
import DGamma.R267ImageOrdinals
import DGamma.R267InspectBundleOrder
import DGamma.R267LinkReport
import DGamma.R267ReadBundlePhases
import Decidable.Equality

%default total
%unbound_implicits off

||| Start the link pass with no earlier births, regardless of which raw
||| names happen to be present in the enclosing source registry.
public export
0 r267CertifyBundleCells :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd, first, boundary, start, end : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {owner : name} -> {core : Transitions first boundary} -> {tape : Transitions start end} ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq target ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  {front : Transitions initial start} -> {0 readback : R264BundleReadback nameEq keyEq owner core [] tape} ->
  (cells : R267BundleCells chain front readback) ->
  (phases : R267BundlePhases cells ** (R267BundleOrder (r267ImageOrdinals cells), R267LinkReport R267LedgerEmpty phases))
r267CertifyBundleCells chain oldBundle newBundle unique cells =
  package (r267ReadBundlePhases chain oldBundle newBundle unique cells)
  where
    0 package : (phases : R267BundlePhases cells) ->
      (readback : R267BundlePhases cells ** (R267BundleOrder (r267ImageOrdinals cells), R267LinkReport R267LedgerEmpty readback))
    package phases = (phases ** (r267InspectBundleOrder (r267ImageOrdinals cells),
      r267BuildLinks chain oldBundle newBundle unique R267LedgerEmpty phases))
