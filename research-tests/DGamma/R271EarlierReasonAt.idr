module DGamma.R271EarlierReasonAt

import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R267BirthLedger
import DGamma.R267SelectLedgerBirth
import DGamma.R269LocalHit

%default total
%unbound_implicits off

||| Evidence for the actual EarlierForcedRoot branch of a source birth.
||| The selected occurrence is historical, not claimed still live.
||| KeyReleased is handled separately, with its own physical duty.
public export
0 R271EarlierReasonAt : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd, first, boundary, start, end : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} ->
  {owner, root : name} -> {core : Transitions first boundary} -> {component : Component key value world error} ->
  (front : Transitions initial start) -> (segment : Transitions start end) ->
  {prior : List name} -> R267BirthLedger chain prior ->
  {hit : LocatedActionOccurrence (OInsert root Root component) target} ->
  R269LocalHit front segment hit -> AttachedReason nameEq owner core prior component -> Type
R271EarlierReasonAt front segment ledger birth (KeyReleased _) = Unit
R271EarlierReasonAt front segment ledger birth (EarlierForcedRoot member) =
  (previous : R269LocalHit front segment (DPair.snd (r267SelectLedgerBirth ledger member)) **
   LT (locatedActionOrdinal (localHit previous)) (locatedActionOrdinal (localHit birth)))
