module DGamma.R228R182Capital

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP3Support
import DGamma.CP4Support
import DGamma.CP4SupportSolution
import DGamma.CP4SupportQuiescence
import DGamma.CP4RecoveryEffectRespect
import DGamma.CP4DeletionSelectedForeignLifecycleAnchorEndpoint
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.Metatheory
import DGamma.Unified
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R39RelationalMapAlgebraPositive
import DGamma.R228R182State
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Every effect state at the actual empty key/Unit type has identical ambient and table observations.
public export
0 restoredEmptyWorldRelated : (left, right : EffectState Nat R45Key R45Value Unit) -> EffectStateRelated r45KeyEq left right
restoredEmptyWorldRelated (MkEffectState () leftTables) (MkEffectState () rightTables) =
  MkEffectStateRelated Refl (\selected => trans (emptyTableRows (leftTables selected)) (sym (emptyTableRows (rightTables selected))))
  where
    0 emptyTableRows : (context : CoeffectContext R45Key R45Value) -> bindings context = []
    emptyTableRows (MkCoeffectContext [] unique) = Refl
    emptyTableRows (MkCoeffectContext (Bind key value :: rest) unique) = case key of _ impossible

||| Pointwise commutation on the empty observation quotient, respecting actual Maybe failure.
public export
0 restoredCommuteAt :
  (left, right : PartialMap (EffectState Nat R45Key R45Value Unit)) ->
  PartialMapsRelated (EffectStateEquivalence r45KeyEq) left left ->
  PartialMapsRelated (EffectStateEquivalence r45KeyEq) right right ->
  (origin : EffectState Nat R45Key R45Value Unit) ->
  (leftResult, rightResult : Maybe (EffectState Nat R45Key R45Value Unit)) ->
  left origin = leftResult -> right origin = rightResult ->
  PartialRelated (EffectState Nat R45Key R45Value Unit) (EffectStateRelated r45KeyEq)
    (partialCompose left right origin) (partialCompose right left origin)
restoredCommuteAt left right leftRespects rightRespects origin leftResult rightResult leftRuns rightRuns =
  observe leftResult rightResult leftRuns rightRuns
  where
    0 undefinedRight :
      {result : Maybe (EffectState Nat R45Key R45Value Unit)} ->
      PartialRelated (EffectState Nat R45Key R45Value Unit) (EffectStateRelated r45KeyEq) Nothing result ->
      result = Nothing
    undefinedRight PartialUndefined = Refl

    0 bothDefined :
      {first, second : EffectState Nat R45Key R45Value Unit} ->
      {leftResult, rightResult : Maybe (EffectState Nat R45Key R45Value Unit)} ->
      PartialRelated (EffectState Nat R45Key R45Value Unit) (EffectStateRelated r45KeyEq) (Just first) leftResult ->
      PartialRelated (EffectState Nat R45Key R45Value Unit) (EffectStateRelated r45KeyEq) (Just second) rightResult ->
      PartialRelated (EffectState Nat R45Key R45Value Unit) (EffectStateRelated r45KeyEq) leftResult rightResult
    bothDefined (PartialDefined firstRelated) (PartialDefined secondRelated) =
      PartialDefined (restoredEmptyWorldRelated _ _)

    0 observe : (leftResult, rightResult : Maybe (EffectState Nat R45Key R45Value Unit)) ->
      left origin = leftResult -> right origin = rightResult ->
      PartialRelated (EffectState Nat R45Key R45Value Unit) (EffectStateRelated r45KeyEq)
        (partialCompose left right origin) (partialCompose right left origin)
    observe Nothing Nothing leftRuns rightRuns =
      rewrite rightRuns in rewrite leftRuns in PartialUndefined
    observe Nothing (Just afterRight) leftRuns rightRuns =
      rewrite rightRuns in rewrite leftRuns in
      rewrite undefinedRight (replace
        {p = \output => PartialRelated (EffectState Nat R45Key R45Value Unit) (EffectStateRelated r45KeyEq) output (left afterRight)}
        leftRuns (leftRespects (restoredEmptyWorldRelated origin afterRight))) in PartialUndefined
    observe (Just afterLeft) Nothing leftRuns rightRuns =
      rewrite rightRuns in rewrite leftRuns in
      rewrite undefinedRight (replace
        {p = \output => PartialRelated (EffectState Nat R45Key R45Value Unit) (EffectStateRelated r45KeyEq) output (right afterLeft)}
        rightRuns (rightRespects (restoredEmptyWorldRelated origin afterLeft))) in PartialUndefined
    observe (Just afterLeft) (Just afterRight) leftRuns rightRuns =
      rewrite rightRuns in rewrite leftRuns in bothDefined
        (replace {p = \output => PartialRelated (EffectState Nat R45Key R45Value Unit) (EffectStateRelated r45KeyEq) output (left afterRight)}
          leftRuns (leftRespects (restoredEmptyWorldRelated origin afterRight)))
        (replace {p = \output => PartialRelated (EffectState Nat R45Key R45Value Unit) (EffectStateRelated r45KeyEq) output (right afterLeft)}
          rightRuns (rightRespects (restoredEmptyWorldRelated origin afterLeft)))

||| Original generator/iterator respect is retained on arbitrary trace-native transformations.
public export
0 restoredTransformationRespects :
  {first, last : SystemState Nat R45Key R45Value Unit String} ->
  {trace : Transitions first last} -> (actor : Nat) ->
  (transformation : TraceEffectTransformation Nat R45Key Unit String R45Value actor trace) ->
  PartialMapsRelated (EffectStateEquivalence r45KeyEq)
    (runTraceEffectTransformation transformation) (runTraceEffectTransformation transformation)
restoredTransformationRespects actor TraceIdentity related = PartialDefined related
restoredTransformationRespects actor (TraceGenerator generator) related =
  replayTraceGeneratorMapRespects r45KeyEq generator related
restoredTransformationRespects actor (TraceCompose after before) {x} {y} related =
  r39PartialMapsRelatedCompose {keyEq = r45KeyEq}
    (restoredTransformationRespects actor after)
    (restoredTransformationRespects actor before) related

||| Original iterator stability on actual observed foreign output, not on rank/list equality.
public export
0 restoredIteratorObserved :
  {first, last : SystemState Nat R45Key R45Value Unit String} ->
  {trace : Transitions first last} -> (actor : Nat) ->
  (stage : IteratorStage Nat R45Key Unit String R45Value actor trace) ->
  (foreign : PartialMap (EffectState Nat R45Key R45Value Unit)) ->
  (origin : EffectState Nat R45Key R45Value Unit) ->
  (observed : Maybe (EffectState Nat R45Key R45Value Unit)) ->
  (foreign origin = observed) -> IteratorOutcomeStableUnder r45KeyEq stage foreign origin
restoredIteratorObserved actor stage foreign origin Nothing exact = rewrite exact in ()
restoredIteratorObserved actor stage foreign origin (Just moved) exact =
  rewrite exact in iteratorStageOutcomeRelated r45KeyEq stage moved origin
    (restoredEmptyWorldRelated moved origin)

||| Original fifteen-field native R182 bundle, excluding any dependency on the retired fixture.
public export
0 restoredIndependentBundle : ReplayInvariantBundle Nat R45Key Unit String R45Value
  r45Protocol r45NameEq r45KeyEq (restoredIndependentTrace False)
restoredIndependentBundle = MkReplayInvariantBundle
  (reachAligned (Builtin.fst restoredIndependentStructure)) (Builtin.fst (Builtin.snd restoredIndependentStructure)) Refl Refl Refl Refl Refl
  (Builtin.snd (Builtin.snd restoredIndependentStructure))
  (MkTraceIndependent
    (\left, right, distinct, leftT, rightT => \origin => restoredCommuteAt
      (runTraceEffectTransformation leftT) (runTraceEffectTransformation rightT)
      (restoredTransformationRespects left leftT)
      (restoredTransformationRespects right rightT) origin
      (runTraceEffectTransformation leftT origin) (runTraceEffectTransformation rightT origin) Refl Refl)
    (\left, right, distinct, stage, foreign, origin =>
      restoredIteratorObserved left stage (runTraceEffectTransformation foreign)
        origin (runTraceEffectTransformation foreign origin) Refl))
  (registrationDisciplineProvenance r45Protocol r45NameEq (restoredIndependentTrace False) (Builtin.fst (Builtin.snd restoredIndependentStructure)))
  (reachedRegistryProtocolRanked r45Protocol r45NameEq r45KeyEq (Builtin.fst restoredIndependentStructure) (registrationDisciplineProvenance r45Protocol r45NameEq (restoredIndependentTrace False) (Builtin.fst (Builtin.snd restoredIndependentStructure))))
  (reachedRegistryParentRanksIncrease r45Protocol r45NameEq r45KeyEq (Builtin.fst restoredIndependentStructure) (registrationDisciplineProvenance r45Protocol r45NameEq (restoredIndependentTrace False) (Builtin.fst (Builtin.snd restoredIndependentStructure))))
  (disciplinedEndpointPrecedenceAcyclic r45Protocol r45NameEq r45KeyEq
    (restoredIndependentState 6) (Builtin.fst restoredIndependentStructure) (Builtin.fst (Builtin.snd restoredIndependentStructure)))
  (supportCombinedWellFounded r45Protocol r45NameEq (restoredIndependentState 6)
    (reachedRegistryProtocolRanked r45Protocol r45NameEq r45KeyEq (Builtin.fst restoredIndependentStructure) (registrationDisciplineProvenance r45Protocol r45NameEq (restoredIndependentTrace False) (Builtin.fst (Builtin.snd restoredIndependentStructure))))
    (reachedRegistryParentRanksIncrease r45Protocol r45NameEq r45KeyEq (Builtin.fst restoredIndependentStructure) (registrationDisciplineProvenance r45Protocol r45NameEq (restoredIndependentTrace False) (Builtin.fst (Builtin.snd restoredIndependentStructure)))))
  (deletionPremisesGiveSupportMatchesActive r45Protocol r45NameEq r45KeyEq
    (restoredIndependentState 0) (restoredIndependentState 6) (restoredIndependentTrace False)
    (reachAligned (Builtin.fst restoredIndependentStructure)) (Builtin.fst (Builtin.snd restoredIndependentStructure)) Refl Refl Refl Refl (Builtin.snd (Builtin.snd restoredIndependentStructure)))
