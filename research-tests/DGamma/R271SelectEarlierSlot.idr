module DGamma.R271SelectEarlierSlot

import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R267BirthLedger
import DGamma.R267SelectLedgerBirth
import DGamma.R271LedgerBefore

%default total
%unbound_implicits off

||| Follow the source reason's own Elem path; use its precise mapped
||| Insert, not an arbitrary Insert of the same name.
public export
0 r271SelectEarlierSlot : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} ->
  {prior : List name} -> {root : name} -> (at : Nat) -> (ledger : R267BirthLedger chain prior) ->
  (slot : Elem root prior) -> R271LedgerBefore at ledger ->
  LT (locatedActionOrdinal (DPair.snd (r267SelectLedgerBirth ledger slot))) at
r271SelectEarlierSlot at R267LedgerEmpty Here _ impossible
r271SelectEarlierSlot at R267LedgerEmpty (There _) _ impossible
r271SelectEarlierSlot at (R267LedgerBorn _ _ _ _) Here (earlier, _) = earlier
r271SelectEarlierSlot at (R267LedgerBorn _ _ _ later) (There slot) (_, bounds) =
  r271SelectEarlierSlot at later slot bounds
