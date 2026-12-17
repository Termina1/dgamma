module DGamma.R258BundleBlockedAtOpening

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R242Segments
import DGamma.R247BundleHasNoLifecycle
import Decidable.Equality

%default total
%unbound_implicits off

||| On the reached three-segment decomposition, the first cell after the
||| retained cut is the real moved Begin, not a root. No contiguous ordered
||| suffix starting at that cut can contain this first cell.
public export
0 r258BundleBlockedAtOpening :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner, actor, root : name} -> {component : Component key value world error} ->
  {initial, coreStart, cut, oldTailStart, originalEnd, final, end : SystemState name key value world error} ->
  {front : Transitions initial cut} -> {tail : Transitions oldTailStart originalEnd} -> {tape : Transitions initial final} ->
  (core : Transitions coreStart cut) ->
  (segments : R242ThreeSegments name key world error value nameEq keyEq front tail actor root component tape) ->
  (rest : Transitions (segmentOpeningEnd segments) end) ->
  Not (OrderedForcedRootBundle nameEq owner core [] (MoreTransitions (segmentOpening segments) rest))
r258BundleBlockedAtOpening core segments rest claimed =
  case trans (sym (r247BundleHasNoLifecycle claimed OccursHere))
    (cong isLifecycleAction (segmentOpeningAction segments)) of Refl impossible
