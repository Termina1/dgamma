module DGamma.R274FirstExteriorRejectsPlan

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
import DGamma.R274FirstSweepPlan

%default total
%unbound_implicits off

||| Only for this exact finite history: if its first pending root is
||| exterior to the selected left source range, even the first-plan
||| requirement (with sound bounds) fails in this orientation.
public export
0 r274FirstExteriorRejectsPlan : {name, key, world, error : Type} -> {value : key -> Type} ->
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
  Either (LT lo (transitionCount (traceBeforeBlock leftBlock)))
    (LTE (transitionCount (traceBeforeBlock leftBlock) + actorBlockTransitionCount leftBlock) lo) ->
  ((l, r : Nat) -> Elem (l, r) positions -> LT l (actorBlockTransitionCount leftBlock)) ->
  Not (BlockCrossingOriginPlan name key world error value protocol nameEq keyEq source leftBlock rightBlock
    (identityActionRegistrationReplayCorrespondence source) chain positions)
r274FirstExteriorRejectsPlan {leftBlock} {lo} sweep nonempty pending exterior bounded plan =
  case r274FirstSweepPlan sweep nonempty pending plan of
    (l ** r ** (member, exact, _)) => reject l (bounded l r member) (trans exact (actualOrdinal pending)) exterior
  where
    0 reject : (slot : Nat) -> LT slot (actorBlockTransitionCount leftBlock) ->
      transitionCount (traceBeforeBlock leftBlock) + slot = lo ->
      Either (LT lo (transitionCount (traceBeforeBlock leftBlock)))
        (LTE (transitionCount (traceBeforeBlock leftBlock) + actorBlockTransitionCount leftBlock) lo) -> Void
    reject slot bound exact (Left before) = LTImpliesNotGTE before
      (replace {p = LTE (transitionCount (traceBeforeBlock leftBlock))} exact (lteAddRight (transitionCount (traceBeforeBlock leftBlock))))
    reject slot bound exact (Right afterEnd) = LTImpliesNotGTE
      (replace {p = \at => LT at (transitionCount (traceBeforeBlock leftBlock) + actorBlockTransitionCount leftBlock)} exact
        (replace {p = \at => LTE at (transitionCount (traceBeforeBlock leftBlock) + actorBlockTransitionCount leftBlock)}
          (sym (plusSuccRightSucc (transitionCount (traceBeforeBlock leftBlock)) slot))
          (plusLteMonotoneLeft (transitionCount (traceBeforeBlock leftBlock)) (S slot) (actorBlockTransitionCount leftBlock) bound))) afterEnd
