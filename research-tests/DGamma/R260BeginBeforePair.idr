module DGamma.R260BeginBeforePair

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.R260AlignedBegin
import DGamma.R260AlignedRootInsert
import DGamma.R260BeginInsertFrame
import Decidable.Equality

%default total
%unbound_implicits off

||| Same adjacent source pair supplies the root plan, actual later opening,
||| and well-formed earlier cut. No earlier evaluator result is a premise.
public export
0 r260BeginBeforePair : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, middle, last, final : SystemState name key value world error} ->
  (source : Transitions initial final) -> (first : SystemState name key value world error) ->
  (front : Transitions initial first) -> (left : Transition first middle) ->
  (right : Transition middle last) -> (rest : Transitions last final) ->
  appendTransitions front (MoreTransitions left (MoreTransitions right rest)) = source ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  (root, actor : name) -> (component : Component key value world error) ->
  transitionAction left = OInsert root Root component -> transitionAction right = LBegin actor ->
  transitionTag right = LBeginTag -> Not (actor = root) ->
  CheckedEarlyApplication name key world error value nameEq keyEq first (LBegin actor) LBeginTag
r260BeginBeforePair protocol nameEq keyEq source (MkSystemState ambient rows) front left right rest split bundle
    root actor component rootAction beginAction beginTag distinct =
  fst (r260BeginInsertFrame nameEq keyEq root actor component ambient rows
    (r260AlignedRootInsert nameEq keyEq root component ambient rows left right
      (fst (o19SourcePairFacts nameEq keyEq protocol source front left right rest split bundle)) rootAction)
    (r260AlignedBegin nameEq keyEq actor left right
      (fst (o19SourcePairFacts nameEq keyEq protocol source front left right rest split bundle)) beginAction beginTag)
    distinct (fst (snd (o19SourcePairFacts nameEq keyEq protocol source front left right rest split bundle))))
