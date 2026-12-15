module DGamma.R266BundleReleaseFor

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R264FirstBundleRoot
import DGamma.R266ReleaseOccurrence
import DGamma.R266ReturnedRelease
import Decidable.Equality

%default total
%unbound_implicits off

||| An authentic first original root determines which precise release is
||| followed. The empty bundle requests no row or release readback.
public export
0 R266BundleReleaseFor : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd, first, boundary, bundleEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {owner : name} -> {core : Transitions first boundary} -> {bundle : Transitions boundary bundleEnd} ->
  R264FirstBundleRoot nameEq keyEq owner core bundle ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) -> Nat -> Type
R266BundleReleaseFor R264NoBundleRoot chain at = Unit
R266BundleReleaseFor (R264FirstBundleRead _ _ _ release _ _) chain at =
  (observed : R266ReleaseOccurrence release chain at ** R266ReturnedRelease observed)
