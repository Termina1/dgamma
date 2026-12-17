module DGamma.R269CheckPartitionGuard

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R266ReleaseOccurrence
import DGamma.R266ReturnedRelease
import DGamma.R268NativeCut
import DGamma.R269AlignedSegment
import DGamma.R269CheckLocalRelease
import DGamma.R269LocalHit
import DGamma.R269LocalReleaseGuard
import DGamma.R269PartitionGuard
import DGamma.R269ReleasePartition

%default total
%unbound_implicits off

||| Recheck the native Remove guard in either exact segment from the same
||| aligned tape. This is not a guard or grammar for the full bundle.
public export
0 r269CheckPartitionGuard : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd, first, bound : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {owner : name} -> {core : Transitions first bound} -> {component : Component key value world error} ->
  {release : AttachedRelease name key world error value nameEq owner core component} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} -> {coreAt : Nat} ->
  {observed : R266ReleaseOccurrence release chain coreAt} -> R266ReturnedRelease observed ->
  AlignedTransitions name key world error value nameEq keyEq target -> {at, width, original : Nat} ->
  (before : R268NativeCut target at) -> (afterRoot : R268NativeCut target (S at)) ->
  (ownerRead : R268NativeCut (cutBack afterRoot) width) ->
  (partition : R269ReleasePartition before afterRoot ownerRead (returnedRemove observed) original) ->
  R269PartitionGuard {keyEq} release partition
r269CheckPartitionGuard returned aligned before afterRoot ownerRead (MkR269ReleasePartition (Left (_, _, local))) =
  r269CheckLocalRelease returned local (r269AlignedSegment NoTransitions (cutFront before) (cutBack before) (cutExact before) aligned)
r269CheckPartitionGuard returned aligned before afterRoot ownerRead (MkR269ReleasePartition (Right (_, _, local))) =
  r269CheckLocalRelease returned local (r269AlignedSegment (cutFront afterRoot) (cutFront ownerRead) (cutBack ownerRead)
    (trans (cong (appendTransitions (cutFront afterRoot)) (cutExact ownerRead)) (cutExact afterRoot)) aligned)
