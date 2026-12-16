module DGamma.CP5L3R50PathOutcomeAgreement

import DGamma.Calculus
import DGamma.CP4DeletionSelectedForeignLifecycleAdvanceOutcome
import DGamma.CP5L3R50ForeignPath
import DGamma.CP5L3R50StableAtJust
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Compose the failure-aware Definition-60 law on every actual hop. The
||| endpoint-to-source orientation is the orientation of `iteratorYieldsStable`.
public export
0 l3r50PathOutcomeAgreement :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} ->
  {trace : Transitions first last} -> {actor : name} ->
  (keyEq : DecEq key) -> (stage : IteratorStage name key world error value actor trace) ->
  TraceIndependent name key world error value keyEq trace ->
  (source, target : EffectState name key value world) ->
  L3R50ForeignPath trace actor source target ->
  IteratorOutcomeAgreement name key value world error keyEq
    (iteratorStageOutcome stage target) (iteratorStageOutcome stage source)
l3r50PathOutcomeAgreement keyEq stage independent source _ L3R50ForeignRefl =
  iteratorOutcomeAgreementReflexive keyEq stage source
l3r50PathOutcomeAgreement {actor} keyEq stage independent source target
  (L3R50ForeignHop {next} owner distinct move defined later) =
    iteratorOutcomeAgreementTransitive
      (l3r50PathOutcomeAgreement keyEq stage independent next target later)
      (l3r50StableAtJust keyEq stage (runTraceEffectTransformation move) source next defined
        (iteratorYieldsStable independent actor owner distinct stage move source))
