module DGamma.R266InitialResidualSite

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R258RootCursor
import DGamma.R259RootRun
import DGamma.R261TargetInterval
import DGamma.R263LocatedCore
import DGamma.R263ResidueSiteOnSource
import DGamma.R263SourceBodyCut
import DGamma.R263TailOrdinal
import DGamma.R265RunTailTarget
import Data.List
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Seed the physical residual window on the R263 terminal cursor, for
||| every original offset. This precedes all additional residual moves.
public export
0 r266InitialResidualSite : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, position, fuel : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {run : R259RootRun fuel packet} -> {word : List (Action name key value world error, RuleTag)} ->
  {block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner (cursorTrace (rootCursor packet))} ->
  {interval : R261TargetInterval ((LBegin owner, LBeginTag) :: word) run} ->
  (located : R263LocatedCore block interval) -> {request : Action name key value world error} -> {tag : RuleTag} -> {offset : Nat} ->
  R239MeasuredSite request tag offset (appendTransitions (sourceResidue (sourceCut located)) (traceAfterBlock block)) ->
  R239MeasuredSite request tag (S (targetRootOrdinal interval) + offset) (cursorTrace (rootCursor (targetRootCursor interval)))
r266InitialResidualSite {position} {packet} {word} {block} {interval} located {request} {tag} {offset} site =
  r265RunTailTarget (targetTerminal interval) (lteAddRight (S (targetRootOrdinal interval)))
    (replace {p = \at => R239MeasuredSite request tag at (cursorTrace (rootCursor packet))} coordinate
      (r263ResidueSiteOnSource block (sourceCut located) site))
  where
    0 coordinate : transitionCount (traceBeforeBlock block) + S (length word + offset) = S (targetRootOrdinal interval) + offset
    coordinate = trans (cong (+ S (length word + offset)) (sourceContact located))
      (trans (r263TailOrdinal position (length word) offset)
        (trans (plusAssociative position (S (length word)) (S offset))
          (trans (sym (plusSuccRightSucc (position + S (length word)) offset))
            (cong (\at => S (at + offset)) (sym (targetWidth interval))))))
