module DGamma.R265PermitWhenEarly

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.R259ActivationKind
import DGamma.R259ReadActivation
import DGamma.R264ControlRow
import DGamma.R264RegistrationRow
import DGamma.R265ControlPermit
import DGamma.R265GuardFailure
import DGamma.R265PairPermit
import DGamma.R265PostFinishCell
import Decidable.Equality

%default total
%unbound_implicits off

||| Same labels transport the source role's request, never its row.
||| Check distinctness, insertion licensing, or native control readback
||| on the literal pair already observed to have an early evaluation.
public export
0 r265PermitWhenEarly : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (root, owner : name) ->
  (rootPayload : Component key value world error) -> (first, middle, last : SystemState name key value world error) ->
  (left : Transition first middle) -> (right : Transition middle last) ->
  AlignedTransitions name key world error value nameEq keyEq (MoreTransitions left (MoreTransitions right NoTransitions)) ->
  transitionAction left = OInsert root Root rootPayload ->
  {sourceBefore, sourceAfter : SystemState name key value world error} -> {old : Transition sourceBefore sourceAfter} ->
  R265PostFinishCell nameEq keyEq owner old -> transitionAction right = transitionAction old ->
  CheckedEarlyApplication name key world error value nameEq keyEq first (transitionAction right) (transitionTag right) ->
  Either (R265GuardFailure nameEq keyEq root owner first right) (R265PairPermit nameEq keyEq root owner first right)
r265PermitWhenEarly {name} {key} {world} {error} {value} nameEq keyEq root owner rootPayload first middle last
    left right aligned rootLabel {old} role sameRequest early =
  case decEq @{nameEq} (transitionActor right) root of
    Yes same => Left (R265SameActor same)
    No distinct => checkRole role distinct
  where
    0 notActivation : transitionAction right = LLeave owner ->
      r259ReadActivation (transitionAction right) (transitionTag right) = Nothing
    notActivation exact = rewrite exact in Refl

    0 checkRole : R265PostFinishCell nameEq keyEq owner old -> Not (transitionActor right = root) ->
      Either (R265GuardFailure nameEq keyEq root owner first right) (R265PairPermit nameEq keyEq root owner first right)
    checkRole (R265LeaveCell label) distinct =
      Left (R265LeaveOutsideOrientation (trans sameRequest label) (notActivation (trans sameRequest label)))
    checkRole (R265InsertCell child payload row) distinct = case decEq @{nameEq} owner root of
      Yes collision => Left (R265OwnLicensor child payload (trans sameRequest (registrationRequest row)) collision)
      No foreignParent => Right (R265PermitInsert child payload (trans sameRequest (registrationRequest row)) distinct
        (\same => distinct (trans (o19TransitionActorOwner right)
          (trans (cong actionOwner (trans sameRequest (registrationRequest row))) same))) foreignParent early)
    checkRole (R265RetireCell child row) distinct =
      r265ControlPermit nameEq keyEq root owner child rootPayload first middle last left right aligned rootLabel
        LocalRetire (trans sameRequest (controlRequest row)) distinct early
    checkRole (R265RemoveCell child row) distinct =
      r265ControlPermit nameEq keyEq root owner child rootPayload first middle last left right aligned rootLabel
        LocalRemove (trans sameRequest (controlRequest row)) distinct early
