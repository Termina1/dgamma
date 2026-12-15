module DGamma.R263ReadTailOrigin

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R258RootCursor
import DGamma.R259RootRun
import DGamma.R261TargetInterval
import DGamma.R262TargetCut
import DGamma.R263AfterRootSite
import DGamma.R263LocatedCore
import DGamma.R263RunTailOrigin
import DGamma.R263TailOrdinal
import Data.List
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow a particular native target post-root cell back to the source
||| coordinate of the same relative offset after Finish, preserving labels.
public export
0 r263ReadTailOrigin : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, position, fuel : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {run : R259RootRun fuel packet} -> {word : List (Action name key value world error, RuleTag)} ->
  {block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner (cursorTrace (rootCursor packet))} ->
  {interval : R261TargetInterval ((LBegin owner, LBeginTag) :: word) run} ->
  (core : R263LocatedCore block interval) -> {request : Action name key value world error} -> {tag : RuleTag} -> {offset : Nat} ->
  R239MeasuredSite request tag offset (targetAfterRoot (reachedCut core)) ->
  R239MeasuredSite request tag (transitionCount (traceBeforeBlock block) + S (length word + offset))
    (cursorTrace (rootCursor packet))
r263ReadTailOrigin {position} {packet} {word} {block} {interval} core {request} {tag} {offset} site =
  replace {p = \at => R239MeasuredSite request tag at (cursorTrace (rootCursor packet))}
    (sym (trans (cong (+ S (length word + offset)) (sourceContact core)) (r263TailOrdinal position (length word) offset)))
    (r263RunTailOrigin (targetTerminal interval) beyond (r263AfterRootSite (reachedCut core) site))
  where
    0 beyond : LTE (S (targetRootOrdinal interval)) (position + (S (length word) + S offset))
    beyond = replace {p = \at => LTE (S at) (position + (S (length word) + S offset))} (sym (targetWidth interval))
      (replace {p = LTE (S (position + S (length word)))}
        (trans (plusSuccRightSucc position (S (length word) + offset))
          (cong (position +) (plusSuccRightSucc (S (length word)) offset)))
        (LTESucc (plusLteMonotoneLeft position (S (length word)) (S (length word) + offset)
          (lteAddRight (S (length word))))))
