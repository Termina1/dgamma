module DGamma.R273EnlargedImagesInRange

import Data.List
import Data.List.Quantifiers
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19SurfaceSpike
import DGamma.R239PhysicalTail
import DGamma.R268AfterMeasured
import DGamma.R268ImageRibbon
import DGamma.R268NativeCut
import DGamma.R268ReadWord
import DGamma.R268RibbonWord
import DGamma.R270OwnerImageRead
import DGamma.R270RibbonCoverage
import DGamma.R273EnlargedBlock
import DGamma.R273EnlargedChecks
import DGamma.R273EnlargedRange
import DGamma.R273PendingChecks
import DGamma.R273PendingInterval
import DGamma.R273ReadEnlargedSuffix
import DGamma.R273RibbonPastPending
import DGamma.R273RibbonUpper

%default total
%unbound_implicits off

||| If the fresh first-pending branch passes, all original mapped sites
||| really lie in the new block. Both bounds use the exact native read.
public export
0 r273EnlargedImagesInRange : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner, root : name} ->
  {component : Component key value world error} -> {beginAt, pendingAt : Nat} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {pending : R239MeasuredSite (OInsert root Root component) OInsertTag pendingAt tape} ->
  (observed : R273PendingInterval nameEq keyEq owner root component beginAt pendingAt pending) ->
  (bare : R273PendingChecks observed) -> {ownerWord : List (Action name key value world error, RuleTag)} ->
  (ownerRead : R268ReadWord (cutBack (r268AfterMeasured pending)) ownerWord) ->
  {points : List Nat} -> (ribbon : R268ImageRibbon tape points) ->
  (window : R270OwnerImageRead (r268AfterMeasured pending) ownerRead ribbon) ->
  (fresh : R273EnlargedChecks observed (r273ReadEnlargedSuffix observed ownerRead ribbon window)) ->
  All (\at =>
    (LTE (transitionCount (traceBeforeBlock (r273EnlargedBlock observed bare (r273ReadEnlargedSuffix observed ownerRead ribbon window) fresh))) at,
     LT at (transitionCount (traceBeforeBlock (r273EnlargedBlock observed bare (r273ReadEnlargedSuffix observed ownerRead ribbon window) fresh)) +
       actorBlockTransitionCount (r273EnlargedBlock observed bare (r273ReadEnlargedSuffix observed ownerRead ribbon window) fresh)))) points
r273EnlargedImagesInRange {beginAt} {pendingAt} observed bare {ownerWord} ownerRead {points} ribbon window fresh =
  finish (r273EnlargedRange observed bare (r273ReadEnlargedSuffix observed ownerRead ribbon window) fresh)
  where
    0 appendWidth : {entry : Type} -> (left, right : List entry) -> length (left ++ right) = length left + length right
    appendWidth [] right = Refl
    appendWidth (_ :: rest) right = cong S (appendWidth rest right)

    0 readEnd : (S pendingAt + transitionCount (cutFront (readSplit ownerRead))) + length (r268RibbonWord ribbon) =
      S pendingAt + length (ownerWord ++ r268RibbonWord ribbon)
    readEnd = trans (cong (\count => (S pendingAt + count) + length (r268RibbonWord ribbon)) (cutWidth (readSplit ownerRead)))
      (trans (sym (plusAssociative (S pendingAt) (length ownerWord) (length (r268RibbonWord ribbon))))
        (cong (S pendingAt +) (sym (appendWidth ownerWord (r268RibbonWord ribbon)))))

    0 combine : {lo, hi : Nat} -> {slots : List Nat} -> LTE lo pendingAt ->
      All (LT pendingAt) slots -> All (\at => LT at hi) slots -> All (\at => (LTE lo at, LT at hi)) slots
    combine lower [] [] = []
    combine lower (after :: rest) (upper :: others) = (transitive lower (lteSuccLeft after), upper) :: combine lower rest others

    0 finish : {lo, hi : Nat} -> (lo = beginAt, hi = S pendingAt + length (ownerWord ++ r268RibbonWord ribbon)) ->
      All (\at => (LTE lo at, LT at hi)) points
    finish (left, right) = combine
      (replace {p = \at => LTE at pendingAt} (sym left)
        (lteSuccLeft (replace {p = LTE (S beginAt)} (bodyEndAt observed) (lteAddRight (S beginAt)))))
      (r273RibbonPastPending pendingAt (transitionCount (cutFront (readSplit ownerRead))) ribbon (exactCoverage window))
      (replace {p = \end => All (\at => LT at end) points} (trans readEnd (sym right))
        (r273RibbonUpper (S pendingAt + transitionCount (cutFront (readSplit ownerRead))) ribbon (exactCoverage window)))
