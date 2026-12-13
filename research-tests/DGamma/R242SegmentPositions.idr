module DGamma.R242SegmentPositions

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.R236NativeTape
import DGamma.R242Segments
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Read back the exact two-edge lifecycle, the exact next root edge,
||| and the entire remaining native tape at absolute positions on one run.
public export
0 r242SegmentPositions :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, cut, oldTailStart, originalEnd, reachedEnd : SystemState name key value world error} ->
  (front : Transitions initial cut) -> {originalTail : Transitions oldTailStart originalEnd} ->
  {actor, root : name} -> {component : Component key value world error} ->
  {reached : Transitions initial reachedEnd} ->
  (segments : R242ThreeSegments name key world error value nameEq keyEq front originalTail actor root component reached) ->
  (r236ReadNativeSlice (transitionCount front) 2 reached =
     (cut ** segmentLifeEnd segments ** MoreTransitions (segmentOpening segments) (MoreTransitions (segmentFinishing segments) NoTransitions)),
   r236ReadNativeSlice (transitionCount front + 2) 1 reached =
     (segmentLifeEnd segments ** segmentRootEnd segments ** MoreTransitions (segmentRoot segments) NoTransitions),
   r236DropNative ((transitionCount front + 2) + 1) reached =
     (segmentRootEnd segments ** segmentSuffix segments))
r242SegmentPositions {name} {key} {world} {error} {value} {initial} {cut} {reachedEnd} front {reached} segments =
  (rewrite sym (segmentAssembly segments) in r236NativeSliceAppend front life (appendTransitions rootOne (segmentSuffix segments)),
   rewrite sym (r236NativeAppendCount front life) in rewrite sym (segmentAssembly segments) in
     rewrite sym (appendTransitionsAssociative front life (appendTransitions rootOne (segmentSuffix segments))) in
       r236NativeSliceAppend (appendTransitions front life) rootOne (segmentSuffix segments),
   rewrite sym (r236NativeAppendCount front life) in
     rewrite sym (r236NativeAppendCount (appendTransitions front life) rootOne) in rewrite sym (segmentAssembly segments) in
       rewrite sym (appendTransitionsAssociative front life (appendTransitions rootOne (segmentSuffix segments))) in
         rewrite sym (appendTransitionsAssociative (appendTransitions front life) rootOne (segmentSuffix segments)) in
           r236NativeDroppedAppend (appendTransitions (appendTransitions front life) rootOne) (segmentSuffix segments))
  where
    0 life : Transitions cut (segmentLifeEnd segments)
    life = MoreTransitions (segmentOpening segments) (MoreTransitions (segmentFinishing segments) NoTransitions)

    0 rootOne : Transitions (segmentLifeEnd segments) (segmentRootEnd segments)
    rootOne = MoreTransitions (segmentRoot segments) NoTransitions
