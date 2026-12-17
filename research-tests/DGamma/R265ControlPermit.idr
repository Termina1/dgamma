module DGamma.R265ControlPermit

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.R264ControlRow
import DGamma.R265ControlBeforeRoot
import DGamma.R265GuardFailure
import DGamma.R265PairPermit
import DGamma.R265ReadReachedControl
import Decidable.Equality

%default total
%unbound_implicits off

||| Given the observed early equation, check the exact target control
||| role and keep the same resident row at both actual pair cuts.
public export
0 r265ControlPermit : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (root, owner, child : name) ->
  (rootPayload : Component key value world error) -> (first, middle, last : SystemState name key value world error) ->
  (left : Transition first middle) -> (right : Transition middle last) ->
  AlignedTransitions name key world error value nameEq keyEq (MoreTransitions left (MoreTransitions right NoTransitions)) ->
  transitionAction left = OInsert root Root rootPayload ->
  {action : Action name key value world error} -> (control : O19LocalControl child action) ->
  transitionAction right = action -> Not (transitionActor right = root) ->
  CheckedEarlyApplication name key world error value nameEq keyEq first (transitionAction right) (transitionTag right) ->
  Either (R265GuardFailure nameEq keyEq root owner first right) (R265PairPermit nameEq keyEq root owner first right)
r265ControlPermit nameEq keyEq root owner child rootPayload first middle last left right aligned rootLabel control request distinct early =
  case r265ReadReachedControl nameEq keyEq child owner right NoTransitions
    (snd (alignedAppendSplit (MoreTransitions left NoTransitions) (MoreTransitions right NoTransitions) aligned)) control request of
    Left (row ** (found, otherParent)) => Left (R265ControlNotChildOf child control request row found otherParent)
    Right row => Right (R265PermitControl child control row distinct
      (r265ControlBeforeRoot nameEq keyEq root child rootPayload first middle left (MoreTransitions right NoTransitions)
        aligned rootLabel (\same => distinct (trans (o19TransitionActorOwner right)
          (trans (cong actionOwner request) (trans (o19ControlOwner control) same))))
        (controlFiber row) (controlLookup row)) early)
