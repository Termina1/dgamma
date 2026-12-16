module DGamma.CP5L3R51FoldMeasuredPrefix

import DGamma.Calculus
import DGamma.CP4DeletionSelectedForeignLifecycleAdvanceOutcome
import DGamma.CP5L3R51MeasuredPrefix
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Compose edge-specific derivations on a literal measured segment. The
||| embedding accumulates actual OccursLater constructors under each head.
public export
0 l3r51FoldMeasuredPrefix :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last, source, target : SystemState name key value world error} ->
  {trace : Transitions first last} -> {actor : name} ->
  {classify : {a, b : SystemState name key value world error} -> Transition a b -> Type} ->
  {segment : Transitions source target} -> {width : Nat} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (stage : IteratorStage name key world error value actor trace) ->
  L3R51MeasuredPrefix classify segment width ->
  ({a, b : SystemState name key value world error} -> (edge : Transition a b) ->
    OccursIn edge segment -> OccursIn edge trace) ->
  ({a, b : SystemState name key value world error} -> (edge : Transition a b) ->
    OccursIn edge trace -> classify edge ->
    IteratorOutcomeAgreement name key value world error keyEq
      (iteratorStageOutcome stage (projectEffectState @{nameEq} b))
      (iteratorStageOutcome stage (projectEffectState @{nameEq} a))) ->
  IteratorOutcomeAgreement name key value world error keyEq
    (iteratorStageOutcome stage (projectEffectState @{nameEq} target))
    (iteratorStageOutcome stage (projectEffectState @{nameEq} source))
l3r51FoldMeasuredPrefix {source} nameEq keyEq stage L3R51PrefixEnd _ _ =
  iteratorOutcomeAgreementReflexive keyEq stage (projectEffectState @{nameEq} source)
l3r51FoldMeasuredPrefix nameEq keyEq stage (L3R51PrefixStep {edge} role rest) embed edgeRead =
  iteratorOutcomeAgreementTransitive
    (l3r51FoldMeasuredPrefix nameEq keyEq stage rest (\next, occurs => embed next (OccursLater occurs)) edgeRead)
    (edgeRead edge (embed edge OccursHere) role)
