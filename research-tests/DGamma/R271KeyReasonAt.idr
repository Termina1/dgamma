module DGamma.R271KeyReasonAt

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R268NativeCut
import DGamma.R271KeyReleaseAt

%default total
%unbound_implicits off

||| Only a KeyReleased reason demands a Remove witness. An earlier-root
||| reason does not silently acquire a key or a release candidate.
public export
0 R271KeyReasonAt : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd, first, bound : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  {owner, root : name} -> {core : Transitions first bound} -> {component : Component key value world error} ->
  (coreAt : Nat) -> {at, width : Nat} -> (before : R268NativeCut target at) -> (afterRoot : R268NativeCut target (S at)) ->
  (ownerRead : R268NativeCut (cutBack afterRoot) width) ->
  (birth : LocatedActionOccurrence (OInsert root Root component) target) -> {prior : List name} ->
  AttachedReason nameEq owner core prior component -> Type
R271KeyReasonAt chain coreAt before afterRoot ownerRead birth (KeyReleased release) =
  R271KeyReleaseAt {chain} release coreAt before afterRoot ownerRead birth
R271KeyReasonAt chain coreAt before afterRoot ownerRead birth (EarlierForcedRoot _) = Unit
