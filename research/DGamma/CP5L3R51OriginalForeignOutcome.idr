module DGamma.CP5L3R51OriginalForeignOutcome

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4DeletionSelectedForeignLifecycleAdvanceOutcome
import DGamma.CP4RecoveryEffectRespect
import DGamma.CP5L3R50StableAtJust
import DGamma.CP5L3R51OriginalForwardFrame
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| One actual foreign edge preserves the outcome of an arbitrary fixed
||| same-tape descriptor, read at the two physical cuts. Definition 60 is
||| used at the generated image; effect respect crosses the relational frame.
public export
0 l3r51OriginalForeignOutcome :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} ->
  {trace : Transitions first last} -> {actor : name} ->
  (compareKeyEq : DecEq key) -> (edgeNameEq : DecEq name) -> (edgeKeyEq : DecEq key) ->
  (stage : IteratorStage name key world error value actor trace) ->
  TraceIndependent name key world error value compareKeyEq trace ->
  (before, afterState : SystemState name key value world error) ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  (0 checked : checkedApplyAction @{edgeNameEq} @{edgeKeyEq} action before = Just (tag, afterState)) ->
  (0 occurs : OccursIn (Fired {before = before} {afterState = afterState}
    edgeNameEq edgeKeyEq action tag checked) trace) ->
  Not (actor = actionOwner action) ->
  IteratorOutcomeAgreement name key value world error compareKeyEq
    (iteratorStageOutcome stage (projectEffectState @{edgeNameEq} afterState))
    (iteratorStageOutcome stage (projectEffectState @{edgeNameEq} before))
l3r51OriginalForeignOutcome {actor} compareKeyEq edgeNameEq edgeKeyEq stage independent
    before afterState action tag checked occurs foreignOwner =
  case l3r51OriginalForwardFrame edgeNameEq edgeKeyEq before afterState action tag checked occurs of
    (image ** (runs, framed)) => iteratorOutcomeAgreementTransitive
      (iteratorStageOutcomeRelated compareKeyEq stage (projectEffectState @{edgeNameEq} afterState) image
        (MkEffectStateRelated (sym (ambientExact framed)) (\selected => sym (tablesExact framed selected))))
      (l3r50StableAtJust compareKeyEq stage
        (runTraceEffectTransformation (TraceGenerator
          (ActualForwardGenerator before afterState edgeNameEq edgeKeyEq action tag checked occurs Refl)))
        (projectEffectState @{edgeNameEq} before) image runs
        (iteratorYieldsStable independent actor (actionOwner action) foreignOwner stage
          (TraceGenerator (ActualForwardGenerator before afterState edgeNameEq edgeKeyEq action tag checked occurs Refl))
          (projectEffectState @{edgeNameEq} before)))
