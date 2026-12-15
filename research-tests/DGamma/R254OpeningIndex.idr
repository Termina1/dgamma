module DGamma.R254OpeningIndex

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceRankObservationSpike
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.CP5O19CartesianColumnsSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.Metatheory
import DGamma.R254FirstPolicyIndex
import DGamma.R254LifeBy
import DGamma.R254LifeByApprove
import DGamma.R254LifeByVerdict
import Data.List
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| First lifecycle position of the actor in the observed word equals its
||| physical opening ordinal, by the real block's no-earlier certificate.
public export
0 r254OpeningIndex :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last : SystemState name key value world error} -> {tape : Transitions first last} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq actor tape) ->
  r254FirstPolicyIndex (r254LifeBy nameEq actor) (o19ActionWord tape) = Just (transitionCount (traceBeforeBlock block))
r254OpeningIndex {name} {key} {world} {error} {value} {nameEq} {actor} block =
  rewrite sym (blockDecomposition block) in
  rewrite o19ActionWordAppend (traceBeforeBlock block)
    (MoreTransitions (beginTransition (blockOpening block)) (appendTransitions (blockBody block) (traceAfterBlock block))) in
  scan (traceBeforeBlock block) (noEarlierLifecycle block)
    (o19ActionWord (appendTransitions (blockBody block) (traceAfterBlock block)))
  where
    0 scan : {start, end : SystemState name key value world error} ->
      (leading : Transitions start end) -> NoLifecycleBy actor leading -> (rest : List (Action name key value world error)) ->
      r254FirstPolicyIndex (r254LifeBy nameEq actor) (o19ActionWord leading ++ LBegin actor :: rest) = Just (transitionCount leading)
    scan NoTransitions NoLifecycleByEnd rest = rewrite r254LifeByApprove nameEq actor (the (Action name key value world error) (LBegin actor)) (Refl, Refl) in Refl
    scan (MoreTransitions step tail) (NoLifecycleByStep _ _ notHere later) rest =
      case r254LifeByVerdict nameEq actor (transitionAction step) of
        Left ((life, owner), _) => void (notHere life (trans (o19TransitionActorOwner step) owner))
        Right (_, skipped) => rewrite skipped in cong (map S) (scan tail later rest)
