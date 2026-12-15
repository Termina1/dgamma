module DGamma.R271LocateExactOwnerRelease

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R266ReleaseOccurrence
import DGamma.R268NativeCut
import DGamma.R269LocalHit
import DGamma.R269LocalReleaseGuard
import DGamma.R269PartitionGuard
import DGamma.R269ReleaseBirthGuards
import DGamma.R269ReleasePartition
import DGamma.R271CrossedOutsideOwner
import DGamma.R271KeyReleaseAt

%default total
%unbound_implicits off

||| Distinguish native owner-residue localization from a proof that this
||| exact crossed Remove lies outside it. To call the residue an owner
||| core still requires ActorLifecycleCore on that particular segment.
public export
0 r271LocateExactOwnerRelease : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd, first, bound : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} ->
  {owner, root : name} -> {core : Transitions first bound} -> {component : Component key value world error} ->
  {release : AttachedRelease name key world error value nameEq owner core component} -> {coreAt, at, width : Nat} ->
  {before : R268NativeCut target at} -> {afterRoot : R268NativeCut target (S at)} ->
  {ownerRead : R268NativeCut (cutBack afterRoot) width} ->
  {birth : LocatedActionOccurrence (OInsert root Root component) target} ->
  (observed : R271KeyReleaseAt {chain} release coreAt before afterRoot ownerRead birth) ->
  Either (Not (R269LocalHit (cutFront afterRoot) (cutFront ownerRead) (returnedRemove (releaseImage observed))))
    (local : R269LocalHit (cutFront afterRoot) (cutFront ownerRead) (returnedRemove (releaseImage observed)) **
      R269LocalReleaseGuard {keyEq} release local)
r271LocateExactOwnerRelease {afterRoot} {ownerRead} (MkR271KeyReleaseAt image _ (MkR269ReleasePartition (Left (_, crossed, _))) _ _) =
  Left (r271CrossedOutsideOwner afterRoot ownerRead {hit = returnedRemove image} crossed)
r271LocateExactOwnerRelease (MkR271KeyReleaseAt _ _ (MkR269ReleasePartition (Right (_, _, local))) guards _) =
  Right (local ** guardAtLocalRelease guards)
