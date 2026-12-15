module DGamma.R271ReadKeyReleaseAt

import Control.Relation
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R266FollowRelease
import DGamma.R266ReadReturnedRelease
import DGamma.R266ReleaseOccurrence
import DGamma.R266ReturnedRelease
import DGamma.R268NativeCut
import DGamma.R269CheckReleaseBirth
import DGamma.R269ReleasePartition
import DGamma.R271KeyReleaseAt
import DGamma.R271ReleaseBeforeOwnerEnd

%default total
%unbound_implicits off

||| Follow the supplied source release and pair it with the specified
||| mapped birth at or beyond this owner end, not just its first birth.
||| The partitioner consumes the exact reached Remove, not a row name.
public export
0 r271ReadKeyReleaseAt : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd, first, bound : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  (front : Transitions initial first) -> (core : Transitions first bound) -> (back : Transitions bound sourceEnd) ->
  appendTransitions front (appendTransitions core back) = source ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq target ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  UniqueRawNameInsertions name key world error value nameEq keyEq target ->
  {owner, root : name} -> {component : Component key value world error} ->
  (release : AttachedRelease name key world error value nameEq owner core component) ->
  {at, width : Nat} -> (before : R268NativeCut target at) -> (afterRoot : R268NativeCut target (S at)) ->
  (ownerRead : R268NativeCut (cutBack afterRoot) width) ->
  ((observed : R266ReleaseOccurrence release chain (transitionCount front)) ->
    R269ReleasePartition before afterRoot ownerRead (returnedRemove observed)
      (transitionCount front + locatedActionOrdinal (releaseOccurrence release))) ->
  (birth : LocatedActionOccurrence (OInsert root Root component) target) ->
  LTE (S at + transitionCount (cutFront ownerRead)) (locatedActionOrdinal birth) ->
  R271KeyReleaseAt {chain} release (transitionCount front) before afterRoot ownerRead birth
r271ReadKeyReleaseAt {source} chain front core back split old new uniqueSource uniqueTarget release
    before afterRoot ownerRead locate birth under =
  close (r266FollowRelease source front core back split release chain)
  where
    0 close : (observed : R266ReleaseOccurrence release chain (transitionCount front)) ->
      R271KeyReleaseAt {chain} release (transitionCount front) before afterRoot ownerRead birth
    close observed = check observed (r266ReadReturnedRelease observed old new uniqueSource) (locate observed)
      where
        0 check : (hit : R266ReleaseOccurrence release chain (transitionCount front)) -> R266ReturnedRelease hit ->
          R269ReleasePartition before afterRoot ownerRead (returnedRemove hit)
            (transitionCount front + locatedActionOrdinal (releaseOccurrence release)) ->
          R271KeyReleaseAt {chain} release (transitionCount front) before afterRoot ownerRead birth
        check hit readback location = MkR271KeyReleaseAt hit readback location
          (r269CheckReleaseBirth readback new uniqueTarget birth before afterRoot ownerRead location)
          (transitive (r271ReleaseBeforeOwnerEnd location) under)
