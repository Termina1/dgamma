module DGamma.R266ReadBundleRelease

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R264FirstBundleRoot
import DGamma.R266BundleReleaseFor
import DGamma.R266FollowRelease
import DGamma.R266ReadReturnedRelease
import DGamma.R266ReleaseOccurrence
import DGamma.R266ReturnedRelease
import Decidable.Equality

%default total
%unbound_implicits off

||| Read only the authentic release of the original first bundle root.
||| No replacement Remove is searched for in the returned trace.
public export
0 r266ReadBundleRelease : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd, first, boundary, bundleEnd : SystemState name key value world error} ->
  (source : Transitions initial sourceEnd) -> {target : Transitions initial targetEnd} ->
  (front : Transitions initial first) -> (core : Transitions first boundary) -> (back : Transitions boundary sourceEnd) ->
  appendTransitions front (appendTransitions core back) = source ->
  {owner : name} -> {bundle : Transitions boundary bundleEnd} ->
  (firstRoot : R264FirstBundleRoot nameEq keyEq owner core bundle) ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq target ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  R266BundleReleaseFor firstRoot chain (transitionCount front)
r266ReadBundleRelease source front core back exact R264NoBundleRoot chain oldBundle reachedBundle unique = ()
r266ReadBundleRelease source front core back exact (R264FirstBundleRead _ _ _ release _ _) chain oldBundle reachedBundle unique =
  check (r266FollowRelease source front core back exact release chain)
  where
    0 check : (observed : R266ReleaseOccurrence release chain (transitionCount front)) ->
      (matched : R266ReleaseOccurrence release chain (transitionCount front) ** R266ReturnedRelease matched)
    check observed = (observed ** r266ReadReturnedRelease observed oldBundle reachedBundle unique)
