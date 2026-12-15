module DGamma.R269PartitionGuard

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.R268NativeCut
import DGamma.R269LocalHit
import DGamma.R269LocalReleaseGuard
import DGamma.R269ReleasePartition

%default total
%unbound_implicits off

||| Demand the same native guard on the exact branch of the partition,
||| without rewriting a crossed release as part of the unprocessed core.
public export
0 R269PartitionGuard : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, first, bound : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {owner : name} -> {core : Transitions first bound} -> {component : Component key value world error} ->
  (release : AttachedRelease name key world error value nameEq owner core component) ->
  {at, width, original : Nat} -> {before : R268NativeCut tape at} -> {afterRoot : R268NativeCut tape (S at)} ->
  {ownerRead : R268NativeCut (cutBack afterRoot) width} -> {hit : LocatedActionOccurrence (ORemove (releasedChild release)) tape} ->
  R269ReleasePartition before afterRoot ownerRead hit original -> Type
R269PartitionGuard {keyEq} release (MkR269ReleasePartition (Left (_, _, local))) = R269LocalReleaseGuard {keyEq} release local
R269PartitionGuard {keyEq} release (MkR269ReleasePartition (Right (_, _, local))) = R269LocalReleaseGuard {keyEq} release local
