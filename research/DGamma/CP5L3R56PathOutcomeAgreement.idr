module DGamma.CP5L3R56PathOutcomeAgreement

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Core
import DGamma.CP4DeletionSelectedForeignLifecycleAdvanceOutcome
import DGamma.CP4RecoveryEffectRespect
import DGamma.CP5L3R50StableAtJust
import DGamma.CP5L3R56ForeignPath
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Compose exact relation respect and failure-aware stability on this
||| path. The endpoint-to-source agreement observes the yielded inverse
||| and continuation, not equality of the forward outputs.
public export
0 l3r56PathOutcomeAgreement :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} -> {actor : name} ->
  (keyEq : DecEq key) -> (stage : IteratorStage name key world error value actor whole) ->
  TraceIndependent name key world error value keyEq whole ->
  {source, target : EffectState name key value world} ->
  L3R56ForeignPath keyEq actor whole source target ->
  IteratorOutcomeAgreement name key value world error keyEq (iteratorStageOutcome stage target) (iteratorStageOutcome stage source)
l3r56PathOutcomeAgreement keyEq stage independent {source} L3R56Stay =
  iteratorOutcomeAgreementReflexive keyEq stage source
l3r56PathOutcomeAgreement keyEq stage independent {source} (L3R56Bridge {middle} related tail) =
  iteratorOutcomeAgreementTransitive (l3r56PathOutcomeAgreement keyEq stage independent tail)
    (iteratorStageOutcomeRelated keyEq stage middle source (symmetric (EffectStateEquivalence keyEq) related))
l3r56PathOutcomeAgreement {actor} keyEq stage independent {source}
    (L3R56Actual {middle} before afterState edgeNameEq edgeKeyEq action tag checked occurs foreignActor runs tail) =
  iteratorOutcomeAgreementTransitive (l3r56PathOutcomeAgreement keyEq stage independent tail)
    (l3r50StableAtJust keyEq stage
      (runTraceEffectTransformation (TraceGenerator
        (ActualForwardGenerator before afterState edgeNameEq edgeKeyEq action tag checked occurs Refl))) source middle runs
      (iteratorYieldsStable independent actor (actionOwner action) foreignActor stage
        (TraceGenerator (ActualForwardGenerator before afterState edgeNameEq edgeKeyEq action tag checked occurs Refl)) source))
