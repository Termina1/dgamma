module DGamma.R271KeyFitsAt

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R266ReleaseOccurrence
import DGamma.R268NativeCut
import DGamma.R269LocalHit
import DGamma.R269LocalReleaseGuard
import DGamma.R271KeyReasonAt
import DGamma.R271KeyReleaseAt

%default total
%unbound_implicits off

||| Membership duty for the original selected Remove in the surviving
||| owner residue. It is not the existence of some interchangeable Remove.
public export
0 R271KeyFitsAt : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd, first, bound : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  {owner, root : name} -> {core : Transitions first bound} -> {component : Component key value world error} ->
  (coreAt : Nat) -> {at, width : Nat} -> (before : R268NativeCut target at) -> (afterRoot : R268NativeCut target (S at)) ->
  (ownerRead : R268NativeCut (cutBack afterRoot) width) ->
  (birth : LocatedActionOccurrence (OInsert root Root component) target) -> {prior : List name} ->
  (reason : AttachedReason nameEq owner core prior component) -> R271KeyReasonAt chain coreAt before afterRoot ownerRead birth reason -> Type
R271KeyFitsAt {keyEq} chain coreAt before afterRoot ownerRead birth (KeyReleased release) observed =
  (local : R269LocalHit (cutFront afterRoot) (cutFront ownerRead) (returnedRemove (releaseImage observed)) **
    R269LocalReleaseGuard {keyEq} release local)
R271KeyFitsAt chain coreAt before afterRoot ownerRead birth (EarlierForcedRoot _) _ = Unit
