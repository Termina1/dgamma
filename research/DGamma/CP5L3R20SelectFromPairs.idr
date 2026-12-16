module DGamma.CP5L3R20SelectFromPairs

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R18AnchorFailure
import DGamma.CP5L3R18BirthCandidate
import DGamma.CP5L3R18PoolMatch
import DGamma.CP5L3R18SelectBirthInPool
import DGamma.CP5L3R20ActivationLedgers
import DGamma.CP5L3R20ActivationPair
import Decidable.Equality

%default total
%unbound_implicits off

||| Executable finite-pool selection with certified input activation
||| pairs. `OnlyInPool` remains a key/cardinality result, not a proof of
||| structural eligibility, residency, or completeness of the pool.
public export
l3r20SelectFromPairs :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {opsL, opsR : List (Action Nat Void (const Unit) Unit Void)} ->
  {endL, endR : SystemState Nat Void (const Unit) Unit Void} ->
  {protocol : RegistrationProtocol Void (const Unit) Unit Void} ->
  {left : L3R15Cursor nameEq keyEq opsL endL} ->
  {right : L3R15Cursor nameEq keyEq opsR endR} ->
  DecEq Nat -> DecEq (Nat, Nat, List (Nat, Nat, Nat)) ->
  List (L3R20ActivationPair protocol left right) ->
  L3R18BirthCandidate protocol left -> List (L3R18BirthCandidate protocol right) ->
  Either L3R18AnchorFailure (L3R18PoolMatch (L3R18BirthCandidate protocol right))
l3r20SelectFromPairs natEq keyEq pairs query pool = case l3r20ActivationLedgers pairs of
  (leftTable, rightTable) => l3r18SelectBirthInPool natEq keyEq leftTable rightTable query pool
