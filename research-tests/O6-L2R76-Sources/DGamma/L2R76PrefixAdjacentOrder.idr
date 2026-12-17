module DGamma.L2R76PrefixAdjacentOrder

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R72CommonExternalPrefix

%default total
%unbound_implicits off

||| Exchange an internal edge with the same actual Root on each side.
||| The common prefix is source-classified as-is; both skips and the
||| already compared two continuations remain explicit indexed evidence.
export
0 prefixAdjacentOrder : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {initial, boundary, a, b, c, d, x, y : SystemState name key value world error} ->
  (leading : Transitions initial boundary) ->
  (oldInternal : Transition boundary a) -> (oldRoot : Transition a b) -> (oldTail : Transitions b x) ->
  (newRoot : Transition boundary c) -> (newInternal : Transition c d) -> (newTail : Transitions d y) ->
  (action : Action name key value world error) ->
  (0 oLabel : transitionAction oldRoot = action) -> (0 nLabel : transitionAction newRoot = action) ->
  (0 oRoot : RootOrchestrationStep ne oldRoot) -> (0 nRoot : RootOrchestrationStep ne newRoot) ->
  (0 oInternal : Not (RootOrchestrationStep ne oldInternal)) -> (0 nInternal : Not (RootOrchestrationStep ne newInternal)) ->
  SameExternalOrchestration ne oldTail newTail ->
  SameExternalOrchestration ne
    (appendTransitions leading (MoreTransitions oldInternal (MoreTransitions oldRoot oldTail)))
    (appendTransitions leading (MoreTransitions newRoot (MoreTransitions newInternal newTail)))
prefixAdjacentOrder ne leading oldInternal oldRoot oldTail newRoot newInternal newTail action oLabel nLabel oRoot nRoot oInternal nInternal same =
  commonExternalPrefix ne leading (MoreTransitions oldInternal (MoreTransitions oldRoot oldTail))
    (MoreTransitions newRoot (MoreTransitions newInternal newTail))
    (SkipLeftInternal oldInternal (MoreTransitions oldRoot oldTail) oInternal
      (MatchExternalInput action oldRoot oldTail oRoot newRoot (MoreTransitions newInternal newTail) nRoot oLabel nLabel
        (SkipRightInternal newInternal newTail nInternal same)))
