module DGamma.R271ReadEarlierReasonAt

import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R267BirthLedger
import DGamma.R267SelectLedgerBirth
import DGamma.R269LocalHit
import DGamma.R270LedgerInWindow
import DGamma.R270SelectLocalBirth
import DGamma.R271EarlierReasonAt
import DGamma.R271LedgerBefore
import DGamma.R271LocalEarlier
import DGamma.R271SelectEarlierSlot

%default total
%unbound_implicits off

||| Follow exactly the recorded earlier-root reason. The historical
||| ledger slots and their bounds are advanced independently of controls.
public export
0 r271ReadEarlierReasonAt : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd, first, boundary, start, end : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} ->
  {owner, root : name} -> {core : Transitions first boundary} -> {component : Component key value world error} ->
  (front : Transitions initial start) -> (segment : Transitions start end) ->
  {prior : List name} -> (ledger : R267BirthLedger chain prior) -> R270LedgerInWindow front segment ledger ->
  {hit : LocatedActionOccurrence (OInsert root Root component) target} ->
  (birth : R269LocalHit front segment hit) -> R271LedgerBefore (locatedActionOrdinal hit) ledger ->
  (reason : AttachedReason nameEq owner core prior component) -> R271EarlierReasonAt front segment ledger birth reason
r271ReadEarlierReasonAt front segment ledger locations birth bounds (KeyReleased _) = ()
r271ReadEarlierReasonAt front segment ledger locations {hit} birth bounds (EarlierForcedRoot member) =
  (r270SelectLocalBirth front segment ledger member locations **
   r271LocalEarlier front (r270SelectLocalBirth front segment ledger member locations) birth
     (r271SelectEarlierSlot (locatedActionOrdinal hit) ledger member bounds))
