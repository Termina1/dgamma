module DGamma.R273ImagesOutsidePendingBlock

import Data.List.Quantifiers
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.R239PhysicalTail
import DGamma.R268AfterMeasured
import DGamma.R268ImageRibbon
import DGamma.R268NativeCut
import DGamma.R268ReadWord
import DGamma.R270OwnerImageRead
import DGamma.R270RibbonCoverage
import DGamma.R273PendingBlock
import DGamma.R273PendingBlockRange
import DGamma.R273PendingChecks
import DGamma.R273PendingInterval
import DGamma.R273RibbonPastPending

%default total
%unbound_implicits off

||| On the exact R270 post-pending window, every original mapped cell is
||| strictly beyond this candidate's operational range. Any obligation
||| requiring even one of them in this block therefore fails at its end.
public export
0 r273ImagesOutsidePendingBlock : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner, root : name} ->
  {component : Component key value world error} -> {beginAt, pendingAt : Nat} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {pending : R239MeasuredSite (OInsert root Root component) OInsertTag pendingAt tape} ->
  (observed : R273PendingInterval nameEq keyEq owner root component beginAt pendingAt pending) ->
  (checked : R273PendingChecks observed) -> {word : List (Action name key value world error, RuleTag)} ->
  (ownerRead : R268ReadWord (cutBack (r268AfterMeasured pending)) word) ->
  {points : List Nat} -> (ribbon : R268ImageRibbon tape points) ->
  R270OwnerImageRead (r268AfterMeasured pending) ownerRead ribbon ->
  All (LT (transitionCount (traceBeforeBlock (r273PendingBlock observed checked)) +
    actorBlockTransitionCount (r273PendingBlock observed checked))) points
r273ImagesOutsidePendingBlock {pendingAt} observed checked ownerRead {points} ribbon window =
  replace {p = \end => All (LT end) points} (sym exactEnd)
    (r273RibbonPastPending pendingAt (transitionCount (cutFront (readSplit ownerRead))) ribbon (exactCoverage window))
  where
    0 exactEnd : transitionCount (traceBeforeBlock (r273PendingBlock observed checked)) +
      actorBlockTransitionCount (r273PendingBlock observed checked) = pendingAt
    exactEnd = trans (sym (plusSuccRightSucc (transitionCount (earlier observed)) (transitionCount (body observed))))
      (trans (cong (+ transitionCount (body observed))
        (sym (transitionPrefixLength (earlier observed) (beginTransition (opening observed)))))
        (snd (r273PendingBlockRange observed checked)))
