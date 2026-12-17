module DGamma.R267BirthLedger

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R267BirthPhases
import Decidable.Equality

%default total
%unbound_implicits off

||| A prior-root slot contains a real mapped Insert with its checked
||| native birth phases. Membership alone cannot construct any slot.
public export
data R267BirthLedger :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target -> List name -> Type where
  R267LedgerEmpty :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
    {initial, sourceEnd, targetEnd : SystemState name key value world error} ->
    {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
    {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} ->
    R267BirthLedger chain []
  R267LedgerBorn :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
    {initial, sourceEnd, targetEnd : SystemState name key value world error} ->
    {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
    {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} ->
    {root : name} -> {prior : List name} -> (component : Component key value world error) ->
    (hit : LocatedActionOccurrence (OInsert root Root component) target) ->
    (0 phase : R267BirthPhases chain hit) -> R267BirthLedger chain prior -> R267BirthLedger chain (root :: prior)
