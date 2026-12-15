module DGamma.R269Sweep

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike

%default total
%unbound_implicits off

||| Consecutive rightward transpositions. The physical cut is constrained
||| by each actual node's prefix, not merely by the count of nodes.
public export
data R269Sweep :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  Nat -> Nat -> FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target -> Type where
  R269SweepDone :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
    {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
    {at : Nat} -> R269Sweep at at (FiniteAdjacentSwapDone {name} {key} {world} {error} {value}
      {protocol} {nameEq} {keyEq} {trace = source})
  R269SweepStep :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
    {initial, first, middle, last, sourceEnd, targetEnd : SystemState name key value world error} ->
    {source : Transitions initial sourceEnd} -> {front : Transitions initial first} ->
    {left : Transition first middle} -> {right : Transition middle last} -> {rest : Transitions last sourceEnd} ->
    {orientation : AdjacentSwapOrientationEvidence left right} ->
    {diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right} ->
    {seal : AdjacentSwapResult name key world error value protocol nameEq keyEq source front left right rest diamond} ->
    {target : Transitions initial targetEnd} ->
    {tail : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq (swappedTrace seal) target} ->
    {lo, hi : Nat} -> (0 cut : transitionCount front = lo) -> R269Sweep (S lo) hi tail ->
    R269Sweep lo hi (FiniteAdjacentSwapStep source front left right rest orientation diamond seal target tail)
