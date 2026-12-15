module DGamma.R270SelectLocalBirth

import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R267BirthLedger
import DGamma.R267SelectLedgerBirth
import DGamma.R269LocalHit
import DGamma.R270LedgerInWindow

%default total
%unbound_implicits off

||| Select the very birth used by R267's generation link. The local
||| witness was stored on insertion, not reconstructed from membership.
public export
0 r270SelectLocalBirth : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd, start, end : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} ->
  (front : Transitions initial start) -> (segment : Transitions start end) ->
  {prior : List name} -> {root : name} -> (ledger : R267BirthLedger chain prior) ->
  (member : Elem root prior) -> R270LedgerInWindow front segment ledger ->
  R269LocalHit front segment (DPair.snd (r267SelectLedgerBirth ledger member))
r270SelectLocalBirth front segment R267LedgerEmpty Here _ impossible
r270SelectLocalBirth front segment R267LedgerEmpty (There _) _ impossible
r270SelectLocalBirth front segment (R267LedgerBorn _ _ _ _) Here (local, _) = local
r270SelectLocalBirth front segment (R267LedgerBorn _ _ _ tail) (There next) (_, locations) =
  r270SelectLocalBirth front segment tail next locations
