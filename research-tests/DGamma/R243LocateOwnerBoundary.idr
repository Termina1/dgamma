module DGamma.R243LocateOwnerBoundary

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.R242Segments
import DGamma.R243LastNativeEdge
import DGamma.R243OwnerBoundary
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the original nonempty core to locate its terminal edge directly
||| before the actual moved Begin. The terminal edge is unchanged.
public export
0 r243LocateOwnerBoundary :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, coreStart, coreNext, cut, oldTailStart, originalEnd, reachedEnd : SystemState name key value world error} ->
  (earlier : Transitions initial coreStart) -> (coreHead : Transition coreStart coreNext) ->
  (coreTail : Transitions coreNext cut) -> {originalTail : Transitions oldTailStart originalEnd} ->
  {actor, root : name} -> {component : Component key value world error} ->
  {reached : Transitions initial reachedEnd} ->
  (segments : R242ThreeSegments name key world error value nameEq keyEq
    (appendTransitions earlier (MoreTransitions coreHead coreTail)) originalTail actor root component reached) ->
  R243OwnerBoundary name key world error value nameEq keyEq earlier (MoreTransitions coreHead coreTail) originalTail actor root component segments
r243LocateOwnerBoundary {name} {key} {world} {error} {value} {nameEq} {keyEq} {coreStart} {cut} {reachedEnd}
    earlier coreHead coreTail {originalTail} {actor} {root} {component} {reached} segments =
  consume (r243LastNativeEdge coreHead coreTail)
  where
    0 lastBelongs : {first, stop, end : SystemState name key value world error} ->
      (prior : Transitions first stop) -> (edge : Transition stop end) ->
      OccursIn edge (appendTransitions prior (MoreTransitions edge NoTransitions))
    lastBelongs NoTransitions edge = OccursHere
    lastBelongs (MoreTransitions head rest) edge = OccursLater (lastBelongs rest edge)

    0 consume : (before : SystemState name key value world error **
      prior : Transitions coreStart before ** edge : Transition before cut **
      appendTransitions prior (MoreTransitions edge NoTransitions) = MoreTransitions coreHead coreTail) ->
      R243OwnerBoundary name key world error value nameEq keyEq earlier (MoreTransitions coreHead coreTail) originalTail actor root component segments
    consume (before ** prior ** edge ** exact) =
      MkR243OwnerBoundary before prior edge exact
        (replace {p = OccursIn edge} exact (lastBelongs prior edge))
        (trans (sym (appendTransitionsAssociative (appendTransitions earlier prior) (MoreTransitions edge NoTransitions) suffix))
          (trans (cong (\front => appendTransitions front suffix) exactFront) (segmentAssembly segments)))
        (trans (sym (transitionPrefixLength (appendTransitions earlier prior) edge)) (cong transitionCount exactFront))
      where
        0 suffix : Transitions cut reachedEnd
        suffix = MoreTransitions (segmentOpening segments)
          (MoreTransitions (segmentFinishing segments) (MoreTransitions (segmentRoot segments) (segmentSuffix segments)))
        0 exactFront : appendTransitions (appendTransitions earlier prior) (MoreTransitions edge NoTransitions) =
          appendTransitions earlier (MoreTransitions coreHead coreTail)
        exactFront = trans (appendTransitionsAssociative earlier prior (MoreTransitions edge NoTransitions))
          (cong (appendTransitions earlier) exact)
