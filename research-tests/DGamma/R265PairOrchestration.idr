module DGamma.R265PairOrchestration

import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R264ControlRow
import DGamma.R265PairPermit
import Decidable.Equality

%default total
%unbound_implicits off

||| Supply the exact native right orchestration case and the diamond's
||| left-to-right actor exclusion, in its actual orientation.
public export
0 r265PairOrchestration : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {root, owner : name} ->
  {first, middle, last : SystemState name key value world error} ->
  (left : Transition first middle) -> (right : Transition middle last) ->
  {payload : Component key value world error} -> transitionAction left = OInsert root Root payload ->
  R265PairPermit nameEq keyEq root owner first right ->
  (PaperOrchestrationStep right, Not (transitionActor left = transitionActor right))
r265PairOrchestration left right rootLabel permit = case permit of
  R265PermitInsert _ _ request apart _ _ _ => (PaperInsertStep request, reverseApart apart)
  R265PermitControl _ control row apart _ _ => (o19ControlOrchestration right control (controlRequest row), reverseApart apart)
  where
    0 reverseApart : Not (transitionActor right = root) -> Not (transitionActor left = transitionActor right)
    reverseApart apart same = apart (trans (sym same) (trans (o19TransitionActorOwner left) (cong actionOwner rootLabel)))
