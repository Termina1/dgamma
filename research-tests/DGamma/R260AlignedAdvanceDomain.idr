module DGamma.R260AlignedAdvanceDomain

import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ActualCommutedDomainSpike
import DGamma.CP5O19CommutedDomainSpike
import DGamma.CP5O19AdjacentReplayProducerSpike
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the checked right LAdvance's actual Reloading source and derive the
||| captured right map's earlier domain from independence of this same pair.
public export
0 r260AlignedAdvanceDomain : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, middle, last : SystemState name key value world error} ->
  (left : Transition first middle) -> (right : Transition middle last) ->
  AlignedTransitions name key world error value nameEq keyEq (MoreTransitions left (MoreTransitions right NoTransitions)) ->
  TraceIndependent name key world error value keyEq (MoreTransitions left (MoreTransitions right NoTransitions)) ->
  transitionAction right = LAdvance actor -> Either (transitionTag right = LIterTag) (transitionTag right = LFinishTag) ->
  Not (transitionActor right = transitionActor left) ->
  (PaperAdvanceSource name key world error value nameEq keyEq actor (transitionTag right) middle,
   isJust (partialEffectMapFor nameEq keyEq (LAdvance actor) (transitionTag right) middle (projectEffectState @{nameEq} first)) = True)
r260AlignedAdvanceDomain nameEq keyEq actor {first} {middle} {last} _ _
    (AlignedStep lhs leftTag leftChecked _ (AlignedStep rhs tag rightChecked _ AlignedEnd)) independent action paper distinct =
  case action of
    Refl =>
      (paperAdvanceSource nameEq keyEq actor tag
        (checkedActionProjects nameEq keyEq (LAdvance actor) middle last tag rightChecked) paper,
       cong isJust (partialRunChecked (o19ActualPairEarlyPartialRun nameEq keyEq lhs (LAdvance actor)
         leftTag tag leftChecked rightChecked
         (\same => distinct (trans (sym same) (sym (o19TransitionActorOwner
           (Fired {before = first} {afterState = middle} nameEq keyEq lhs leftTag leftChecked))))) independent)))
