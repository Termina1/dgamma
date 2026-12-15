module DGamma.R271ReasonFromCuts

import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R267BirthLedger
import DGamma.R268NativeCut
import DGamma.R269LocalAttachedRelease
import DGamma.R269LocalHit
import DGamma.R269LocalReleaseGuard
import DGamma.R271EarlierReasonAt
import DGamma.R271KeyFitsAt
import DGamma.R271KeyReasonAt

%default total
%unbound_implicits off

||| Rebuild one actual reason on the reached owner segment. The barrier
||| uses its exact earlier in-window Insert; a key reason uses its exact
||| native local Remove. No choice of a new source reason is permitted.
public export
0 r271ReasonFromCuts : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd, first, bound, start, end : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  {owner, root : name} -> {core : Transitions first bound} -> {component : Component key value world error} ->
  (coreAt : Nat) -> {at, width : Nat} -> (before : R268NativeCut target at) -> (afterRoot : R268NativeCut target (S at)) ->
  (ownerRead : R268NativeCut (cutBack afterRoot) width) ->
  (front : Transitions initial start) -> (segment : Transitions start end) ->
  {prior : List name} -> (ledger : R267BirthLedger chain prior) ->
  {hit : LocatedActionOccurrence (OInsert root Root component) target} -> (birth : R269LocalHit front segment hit) ->
  (reason : AttachedReason nameEq owner core prior component) ->
  (observed : R271KeyReasonAt chain coreAt before afterRoot ownerRead hit reason) ->
  R271EarlierReasonAt front segment ledger birth reason ->
  R271KeyFitsAt chain coreAt before afterRoot ownerRead hit reason observed ->
  AttachedReason nameEq owner (cutFront ownerRead) prior component
r271ReasonFromCuts chain coreAt before afterRoot ownerRead front segment ledger birth (EarlierForcedRoot member) _ (_ ** _) () =
  EarlierForcedRoot member
r271ReasonFromCuts chain coreAt before afterRoot ownerRead front segment ledger birth (KeyReleased release) _ () (local ** guard) =
  KeyReleased (r269LocalAttachedRelease {release} {local} guard)
