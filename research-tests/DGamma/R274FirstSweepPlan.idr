module DGamma.R274FirstSweepPlan

import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R239PhysicalTail
import DGamma.R269Sweep
import DGamma.R274FirstPlanPosition

%default total
%unbound_implicits off

||| Compare the actual pending native occurrence with the left node of
||| the exact same history's first plan cell. The right node is the
||| next ordinal, independently of action-value coincidences.
public export
0 r274FirstSweepPlan : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} ->
  {leftActor, rightActor, root : name} -> {component : Component key value world error} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftActor source} ->
  {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightActor source} ->
  {lo, hi : Nat} -> {positions : List (Nat, Nat)} ->
  R269Sweep lo hi chain -> LT lo hi ->
  (pending : R239MeasuredSite (OInsert root Root component) OInsertTag lo source) ->
  BlockCrossingOriginPlan name key world error value protocol nameEq keyEq source leftBlock rightBlock
    (identityActionRegistrationReplayCorrespondence source) chain positions ->
  (l : Nat ** r : Nat ** (Elem (l, r) positions,
    transitionCount (traceBeforeBlock leftBlock) + l = locatedActionOrdinal (actualOccurrence pending),
    transitionCount (traceBeforeBlock rightBlock) + r = S (locatedActionOrdinal (actualOccurrence pending))))
r274FirstSweepPlan R269SweepDone nonempty pending plan = absurd (succNotLTEpred nonempty)
r274FirstSweepPlan (R269SweepStep cut _) nonempty pending plan = case r274FirstPlanPosition plan of
  (l ** r ** (member, leftAt, rightAt)) => (l ** r ** (member,
    trans leftAt (trans cut (sym (actualOrdinal pending))),
    trans rightAt (cong S (trans cut (sym (actualOrdinal pending))))))
