module DGamma.R270LedgerInWindow

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R267BirthLedger
import DGamma.R269LocalHit

%default total
%unbound_implicits off

||| Lift the R267 ledger with a local occurrence for each of its exact
||| native births. A name in a raw prior list provides no such evidence.
public export
0 R270LedgerInWindow : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd, start, end : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} ->
  (front : Transitions initial start) -> (segment : Transitions start end) ->
  {prior : List name} -> R267BirthLedger chain prior -> Type
R270LedgerInWindow front segment R267LedgerEmpty = Unit
R270LedgerInWindow front segment (R267LedgerBorn _ hit _ later) =
  (R269LocalHit front segment hit, R270LedgerInWindow front segment later)
