module DGamma.R263RejectResidueOrigin

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R239PhysicalTail
import DGamma.R260SameMeasuredLabels
import DGamma.R263ClearMeasuredAt
import DGamma.R263ResidueSiteOnSource
import DGamma.R263SourceBodyCut
import DGamma.R263SourceTailBound
import Data.List
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Refute a particular pulled-back hit: derive its local bound, read the
||| certified clear label at that offset, and compare on the same tape.
public export
0 r263RejectResidueOrigin : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {word : List (Action name key value world error, RuleTag)} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner tape) ->
  (cut : R263SourceBodyCut (blockBody block) word) ->
  NoLifecycleBy owner (appendTransitions (sourceResidue cut) (traceAfterBlock block)) ->
  {request : Action name key value world error} -> {tag : RuleTag} -> {offset : Nat} ->
  R239MeasuredSite request tag (transitionCount (traceBeforeBlock block) + S (length word + offset)) tape ->
  isLifecycleAction request = True -> actionOwner request = owner -> Void
r263RejectResidueOrigin {tape} block cut clear {offset} hit life owned =
  case r263ClearMeasuredAt (appendTransitions (sourceResidue cut) (traceAfterBlock block)) clear offset
      (r263SourceTailBound block cut hit) of
    (observedAction ** observedRule ** (localSite, safe)) =>
      case r260SameMeasuredLabels tape (r263ResidueSiteOnSource block cut localSite) hit of
        (sameAction, _) => safe (trans (cong isLifecycleAction sameAction) life) (trans (cong actionOwner sameAction) owned)
