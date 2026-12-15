module DGamma.R271LedgerBefore

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R267BirthLedger

%default total
%unbound_implicits off

||| Every exact ledger birth is physically before the next target slot.
||| No statement about present registration, liveness or availability.
public export
0 R271LedgerBefore : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} ->
  {prior : List name} -> Nat -> R267BirthLedger chain prior -> Type
R271LedgerBefore at R267LedgerEmpty = Unit
R271LedgerBefore at (R267LedgerBorn _ hit _ later) = (LT (locatedActionOrdinal hit) at, R271LedgerBefore at later)
