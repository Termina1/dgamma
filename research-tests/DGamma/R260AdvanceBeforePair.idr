module DGamma.R260AdvanceBeforePair

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.R260AlignedAdvanceDomain
import DGamma.R260AlignedRootInsert
import DGamma.R260AdvanceInsertFrame
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Unlike the nondependent replacement lemma, this uses an actually absent
||| root and needs neither a left source row nor declaration nondependency.
public export
0 r260AdvanceBeforePair : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, middle, last, final : SystemState name key value world error} ->
  (source : Transitions initial final) -> (first : SystemState name key value world error) ->
  (front : Transitions initial first) -> (left : Transition first middle) ->
  (right : Transition middle last) -> (rest : Transitions last final) ->
  appendTransitions front (MoreTransitions left (MoreTransitions right rest)) = source ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  (root, actor : name) -> (component : Component key value world error) ->
  (rootAction : transitionAction left = OInsert root Root component) -> (advanceAction : transitionAction right = LAdvance actor) ->
  Either (transitionTag right = LIterTag) (transitionTag right = LFinishTag) -> Not (actor = root) ->
  CheckedEarlyApplication name key world error value nameEq keyEq first (LAdvance actor) (transitionTag right)
r260AdvanceBeforePair protocol nameEq keyEq source (MkSystemState ambient rows) front left right rest split bundle
    root actor component rootAction advanceAction paper distinct =
  case o19SourcePairFacts nameEq keyEq protocol source front left right rest split bundle of
    (aligned, wf, independent) => case r260AlignedAdvanceDomain nameEq keyEq actor left right aligned independent advanceAction paper
      (\same => distinct (trans (sym (trans (o19TransitionActorOwner right) (cong actionOwner advanceAction)))
        (trans same (trans (o19TransitionActorOwner left) (cong actionOwner rootAction))))) of
        (native, defined) => r260AdvanceInsertFrame nameEq keyEq root actor component ambient rows
          (r260AlignedRootInsert nameEq keyEq root component ambient rows left right aligned rootAction)
          distinct native defined wf
