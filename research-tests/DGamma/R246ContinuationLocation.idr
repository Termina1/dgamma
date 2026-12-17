module DGamma.R246ContinuationLocation

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19ExpandedCartesianSpike
import DGamma.R246ReachedContinuation

%default total
%unbound_implicits off

||| Lift a native occurrence from the measured continuation to the exact
||| reached tape, preserving its own tag at its offset from the native cut.
public export
0 r246ContinuationLocation :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} ->
  {reached : Transitions initial final} -> {start : Nat} ->
  {requests : List (Action name key value world error)} ->
  (measured : R246ReachedContinuation name key world error value reached start requests) ->
  {action : Action name key value world error} ->
  (local : LocatedActionOccurrence action (continuationTape measured)) ->
  (global : LocatedActionOccurrence action reached **
    (locatedActionOrdinal global = start + locatedActionOrdinal local,
     transitionTag (locatedTransition global) = transitionTag (locatedTransition local)))
r246ContinuationLocation {name} {key} {world} {error} {value} {reached} measured local =
  case o19EmbedLocatedTagged reached (continuationPrefix measured) (continuationTape measured) NoTransitions
    (trans (cong (appendTransitions (continuationPrefix measured)) (finish (continuationTape measured)))
      (continuationExact measured)) local of
    (hit ** (ordinal, tag)) => (hit ** (trans ordinal (cong (\offset => offset + locatedActionOrdinal local) (continuationStart measured)), tag))
  where
    0 finish : {first, end : SystemState name key value world error} ->
       (tape : Transitions first end) -> appendTransitions tape NoTransitions = tape
    finish NoTransitions = Refl
    finish (MoreTransitions edge rest) = cong (MoreTransitions edge) (finish rest)
