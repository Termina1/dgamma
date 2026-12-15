module DGamma.R267SelectLedgerBirth

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R267BirthLedger
import Decidable.Equality
import Data.List.Elem

%default total
%unbound_implicits off

||| Membership selects a slot in the independently produced ledger. The
||| output's payload and occurrence come from that slot, not the name.
public export
0 r267SelectLedgerBirth :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} ->
  {root : name} -> {prior : List name} -> R267BirthLedger chain prior -> Elem root prior ->
  (component : Component key value world error ** LocatedActionOccurrence (OInsert root Root component) target)
r267SelectLedgerBirth R267LedgerEmpty Here impossible
r267SelectLedgerBirth R267LedgerEmpty (There _) impossible
r267SelectLedgerBirth (R267LedgerBorn component hit _ _) Here = (component ** hit)
r267SelectLedgerBirth (R267LedgerBorn _ _ _ tail) (There later) = r267SelectLedgerBirth tail later
