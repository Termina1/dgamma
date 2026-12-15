module DGamma.R263RejectClearHit

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R239PhysicalTail
import DGamma.R260SameMeasuredLabels
import DGamma.R263ClearMeasuredAt
import DGamma.R263EmbedMeasured
import Data.Nat

%default total
%unbound_implicits off

||| On a single whole tape, a mapped lifecycle hit at a bounded slot of
||| an embedded clear segment contradicts that segment's actual evidence.
public export
0 r263RejectClearHit : {name, key, world, error : Type} -> {value : key -> Type} ->
  {owner : name} -> {initial, first, last, final : SystemState name key value world error} ->
  (whole : Transitions initial final) -> (front : Transitions initial first) ->
  (segment : Transitions first last) -> (back : Transitions last final) ->
  appendTransitions front (appendTransitions segment back) = whole ->
  NoLifecycleBy owner segment -> (offset : Nat) -> LT offset (transitionCount segment) ->
  {request : Action name key value world error} -> {tag : RuleTag} ->
  R239MeasuredSite request tag (transitionCount front + offset) whole ->
  isLifecycleAction request = True -> actionOwner request = owner -> Void
r263RejectClearHit whole front segment back exact clear offset bound hit life owned =
  case r263ClearMeasuredAt segment clear offset bound of
    (observedAction ** observedRule ** (localSite, safe)) =>
      case r260SameMeasuredLabels whole (r263EmbedMeasured whole front segment back exact localSite) hit of
        (sameAction, _) => safe (trans (cong isLifecycleAction sameAction) life) (trans (cong actionOwner sameAction) owned)
