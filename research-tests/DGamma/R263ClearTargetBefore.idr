module DGamma.R263ClearTargetBefore

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R258RootCursor
import DGamma.R259RootRun
import DGamma.R261RunEndsAt
import DGamma.R262InspectExterior
import DGamma.R262TargetCut
import DGamma.R263EmbedMeasured
import DGamma.R263ExteriorHitSite
import DGamma.R263RejectClearHit
import DGamma.R263RunPrefixOrigin
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| At the actual target's left cut, any exterior hit would pull back to
||| the strict pre-root prefix, inside the supplied source block's clear
||| exterior. The extra source cell at k is not used in this exclusion.
public export
0 r263ClearTargetBefore : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> (nameEq : DecEq name) -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, position, fuel, reachedAt : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {run : R259RootRun fuel packet} ->
  {reached : R258RootCursor name key world error value protocol nameEq keyEq source root component origin reachedAt} ->
  R261RunEndsAt run reached ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner (cursorTrace (rootCursor packet))) ->
  transitionCount (traceBeforeBlock block) = S position ->
  {word : List (Action name key value world error, RuleTag)} ->
  (cut : R262TargetCut (cursorTrace (rootCursor reached)) position word root component) ->
  NoLifecycleBy owner (targetBefore cut)
r263ClearTargetBefore nameEq {owner} {packet} {reached} ends block contact cut =
  case r262InspectExterior nameEq owner (targetBefore cut) of
    Right clear => clear
    Left hit => case r263ExteriorHitSite hit of
      (at ** request ** tag ** (site, bound, life, owned)) =>
        void (r263RejectClearHit (cursorTrace (rootCursor packet)) NoTransitions
          (traceBeforeBlock block) (MoreTransitions (beginTransition (blockOpening block))
            (appendTransitions (blockBody block) (traceAfterBlock block))) (blockDecomposition block)
          (noEarlierLifecycle block) at
          (replace {p = LT at} (sym contact) (lteSuccRight (replace {p = LT at} (targetBeforeCount cut) bound)))
          (r263RunPrefixOrigin ends (replace {p = LT at} (targetBeforeCount cut) bound)
            (r263EmbedMeasured (cursorTrace (rootCursor reached)) NoTransitions (targetBefore cut)
              (appendTransitions (targetCore cut) (MoreTransitions (targetRootEdge cut) (targetAfterRoot cut)))
              (targetCutExact cut) site)) life owned)
