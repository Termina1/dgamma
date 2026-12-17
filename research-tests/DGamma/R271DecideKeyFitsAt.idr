module DGamma.R271DecideKeyFitsAt

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R266ReleaseOccurrence
import DGamma.R268NativeCut
import DGamma.R269LocalHit
import DGamma.R269LocalReleaseGuard
import DGamma.R271KeyFitsAt
import DGamma.R271KeyReasonAt
import DGamma.R271KeyReleaseAt
import DGamma.R271LocateExactOwnerRelease

%default total
%unbound_implicits off

||| Decide only whether the exact selected occurrence is local to the
||| residue, with its native guard. A No is not a negation of ATTACH.
public export
0 r271DecideKeyFitsAt : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd, first, bound : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  {owner, root : name} -> {core : Transitions first bound} -> {component : Component key value world error} ->
  (coreAt : Nat) -> {at, width : Nat} -> (before : R268NativeCut target at) -> (afterRoot : R268NativeCut target (S at)) ->
  (ownerRead : R268NativeCut (cutBack afterRoot) width) ->
  (birth : LocatedActionOccurrence (OInsert root Root component) target) -> {prior : List name} ->
  (reason : AttachedReason nameEq owner core prior component) ->
  (observed : R271KeyReasonAt chain coreAt before afterRoot ownerRead birth reason) ->
  Dec (R271KeyFitsAt chain coreAt before afterRoot ownerRead birth reason observed)
r271DecideKeyFitsAt chain coreAt before afterRoot ownerRead birth (EarlierForcedRoot _) _ = Yes ()
r271DecideKeyFitsAt chain coreAt before afterRoot ownerRead birth (KeyReleased release) observed =
  case r271LocateExactOwnerRelease observed of
    Left outside => No (\(local ** _) => outside local)
    Right inside => Yes inside
