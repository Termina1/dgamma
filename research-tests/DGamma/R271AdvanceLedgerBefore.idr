module DGamma.R271AdvanceLedgerBefore

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R267BirthLedger
import DGamma.R271LedgerBefore

%default total
%unbound_implicits off

||| Crossing any cell preserves all prior strict bounds, even if the
||| cell removes a root. This is purely a history invariant.
public export
0 r271AdvanceLedgerBefore : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} ->
  {prior : List name} -> (at : Nat) -> (ledger : R267BirthLedger chain prior) ->
  R271LedgerBefore at ledger -> R271LedgerBefore (S at) ledger
r271AdvanceLedgerBefore at R267LedgerEmpty () = ()
r271AdvanceLedgerBefore at (R267LedgerBorn _ _ _ later) (earlier, bounds) =
  (lteSuccRight earlier, r271AdvanceLedgerBefore at later bounds)
