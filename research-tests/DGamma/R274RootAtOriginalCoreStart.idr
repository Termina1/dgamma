module DGamma.R274RootAtOriginalCoreStart

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R239PhysicalTail
import DGamma.R247LocatedCheckedEquation
import DGamma.R268AfterMeasured
import DGamma.R268NativeCut
import DGamma.R268SameCutTail

%default total
%unbound_implicits off

||| On the original tape the pending Insert ends exactly at the source
||| block's Begin cut. The foreign Begin preserves its own fresh Root row.
public export
0 r274RootAtOriginalCoreStart : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {root, owner : name} ->
  {component : Component key value world error} -> {lo : Nat} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner tape) ->
  transitionCount (traceBeforeBlock block) = S lo ->
  (site : R239MeasuredSite (OInsert root Root component) OInsertTag lo tape) ->
  AlignedTransitions name key world error value nameEq keyEq tape -> Not (root = owner) ->
  lookupFiber @{nameEq} root (registry (blockStart block)) = Just (freshFiber component Root)
r274RootAtOriginalCoreStart {nameEq} {keyEq} {root} {owner} {component} {lo} block contact site aligned distinct =
  trans (systemLocalUpdateForeign nameEq root owner distinct (blockPreStart block) (blockStart block)
    (applyActionLocalUpdate nameEq keyEq (LBegin owner) (blockPreStart block) (blockStart block) LBeginTag
      (checkedActionProjects nameEq keyEq (LBegin owner) (blockPreStart block) (blockStart block) LBeginTag (beginEquation (blockOpening block)))))
    (fromInsert site (cong DPair.fst (r268SameCutTail (r268AfterMeasured site)
      (MkR268NativeCut (blockPreStart block) (traceBeforeBlock block)
        (MoreTransitions (beginTransition (blockOpening block)) (appendTransitions (blockBody block) (traceAfterBlock block)))
        contact (blockDecomposition block)) Refl)))
  where
    0 fromInsert : (actual : R239MeasuredSite (OInsert root Root component) OInsertTag lo tape) ->
      cutState (r268AfterMeasured actual) = blockPreStart block ->
      lookupFiber @{nameEq} root (registry (blockPreStart block)) = Just (freshFiber component Root)
    fromInsert (MkR239MeasuredSite hit@(MkLocatedActionOccurrence _ _ _ _ _ _ _) _ _) same =
      replace {p = \state => lookupFiber @{nameEq} root (registry state) = Just (freshFiber component Root)} same
        (oInsertResultLookup nameEq keyEq root Root component (actionBeforeState hit) (actionAfterState hit)
          (transitionTag (locatedTransition hit)) (checkedActionProjects nameEq keyEq (OInsert root Root component)
            (actionBeforeState hit) (actionAfterState hit) (transitionTag (locatedTransition hit))
            (r247LocatedCheckedEquation nameEq keyEq aligned hit)))
