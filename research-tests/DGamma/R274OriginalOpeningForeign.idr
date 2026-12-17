module DGamma.R274OriginalOpeningForeign

import Data.List
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19WholeRootObstructionSpike
import DGamma.R239PhysicalTail
import DGamma.R258RootCursor
import DGamma.R259RootCrossing
import DGamma.R259RootRun
import DGamma.R259StepAdvance
import DGamma.R261RunEndsAt
import DGamma.R261TargetInterval
import DGamma.R263LocatedCore

%default total
%unbound_implicits off

||| The first checked opening crossing is foreign to pending. Read its
||| actual right operand at the original Begin coordinate to identify
||| the owner, rather than assuming a fresh name disequality.
public export
0 r274OriginalOpeningForeign : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, lo, fuel : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin lo} ->
  {run : R259RootRun fuel packet} -> {word : List (Action name key value world error, RuleTag)} ->
  {block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner (cursorTrace (rootCursor packet))} ->
  (interval : R261TargetInterval ((LBegin owner, LBeginTag) :: word) run) ->
  R263LocatedCore block interval -> Not (root = owner)
r274OriginalOpeningForeign {packet} {block} {lo} {word} interval located = read (targetTerminal interval)
  (replace {p = LT lo} (sym (targetWidth interval))
    (replace {p = LT lo} (plusSuccRightSucc lo (length word)) (LTESucc (lteAddRight lo))))
  where
    0 read : {steps : Nat} -> {history : R259RootRun steps packet} -> {at : Nat} ->
      {reached : R258RootCursor name key world error value protocol nameEq keyEq source root component origin at} ->
      R261RunEndsAt history reached -> LT lo at -> Not (root = owner)
    read R261EndsDone nonempty same = succNotLTEpred nonempty
    read (R261EndsAdvanced step _ _) nonempty same = adjacentDistinct (crossed step)
      (trans (o19TransitionActorOwner (headEdge step))
        (trans (cong actionOwner (o19SameOrdinalAction (cursorTrace (rootCursor packet))
          (adjacentRightNodeOccurrence (adjacentResult (crossed step)))
          (MkLocatedActionOccurrence (blockPreStart block) (blockStart block) (traceBeforeBlock block)
            (beginTransition (blockOpening block)) (appendTransitions (blockBody block) (traceAfterBlock block)) Refl (blockDecomposition block))
          (trans (transitionPrefixLength (beforeActionOccurrence (actualOccurrence (rootSite packet))) (locatedTransition (actualOccurrence (rootSite packet))))
            (trans (cong S (actualOrdinal (rootSite packet))) (sym (sourceContact located)))))) (sym same)))
