module DGamma.R274FirstPlanPosition

import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike

%default total
%unbound_implicits off

||| Read the plan's actual first node, not an occurrence chosen by label.
||| At the original tape its prefix occurrence map is the identity.
public export
0 r274FirstPlanPosition : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, first, middle, last, sourceEnd, targetEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {front : Transitions initial first} ->
  {left : Transition first middle} -> {right : Transition middle last} -> {rest : Transitions last sourceEnd} ->
  {orientation : AdjacentSwapOrientationEvidence left right} ->
  {diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right} ->
  {seal : AdjacentSwapResult name key world error value protocol nameEq keyEq source front left right rest diamond} ->
  {target : Transitions initial targetEnd} ->
  {tail : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq (swappedTrace seal) target} ->
  {leftActor, rightActor : name} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftActor source} ->
  {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightActor source} ->
  {positions : List (Nat, Nat)} ->
  BlockCrossingOriginPlan name key world error value protocol nameEq keyEq source leftBlock rightBlock
    (identityActionRegistrationReplayCorrespondence source)
    (FiniteAdjacentSwapStep source front left right rest orientation diamond seal target tail) positions ->
  (l : Nat ** r : Nat ** (Elem (l, r) positions,
    transitionCount (traceBeforeBlock leftBlock) + l = transitionCount front,
    transitionCount (traceBeforeBlock rightBlock) + r = S (transitionCount front)))
r274FirstPlanPosition plan = case foldBlockCrossingOriginPlan plan of
  BlockCrossingsStep {leftPosition} {rightPosition} _ _ _ _ _ _ _ _ _ _ _ leftLabel rightLabel _ _ =>
    (leftPosition ** rightPosition ** (Here,
      trans (sym (sourceNodeIsExactBlockPosition leftLabel)) (currentNodeIsExactOccurrence leftLabel),
      trans (sym (sourceNodeIsExactBlockPosition rightLabel)) (currentNodeIsExactOccurrence rightLabel)))
