module DGamma.R249ReachedOperationalCapital

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the already-reached blocks and premises from the indexed execution.
||| No condition on the nominal right endpoint supplies either field.
public export
0 r249ReachedOperationalCapital :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {before, after : List name} -> {certificate : CertifiedActorPermutation name before after} ->
  {initial, sourceFinal, targetFinal : SystemState name key value world error} ->
  {source : Transitions initial sourceFinal} -> {target : Transitions initial targetFinal} ->
  {blocks : ActorBlockDecomposition name key world error value nameEq keyEq before source} ->
  {premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source} ->
  OperationalActorPermutation name key world error value protocol nameEq keyEq certificate source blocks premises target ->
  (ActorBlockDecomposition name key world error value nameEq keyEq after target,
   ReplayInvariantBundle name key world error value protocol nameEq keyEq target)
r249ReachedOperationalCapital (OperationalActorDone reachedBlocks reachedPremises) = (reachedBlocks, reachedPremises)
r249ReachedOperationalCapital (OperationalActorStep _ _ _ _ _ _ remaining) = r249ReachedOperationalCapital remaining
