module DGamma.R260LicenseAdvance

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.R239PhysicalTail
import DGamma.R258RootCursor
import DGamma.R259ActivationKind
import DGamma.R259HeadLicense
import DGamma.R260AdvanceBeforePair
import DGamma.R260CursorPairSplit
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| License the actual sealed Iter or Finish, including its checked earlier
||| tag. This starts from the reached edge, not its actor's original Begin.
public export
0 r260LicenseAdvance : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
  (packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position) ->
  (actor : name) -> {last : SystemState name key value world error} ->
  (edge : Transition (actionAfterState (actualOccurrence (rootSite packet))) last) ->
  (rest : Transitions last (cursorFinal (rootCursor packet))) ->
  MoreTransitions edge rest = afterActionOccurrence (actualOccurrence (rootSite packet)) ->
  transitionAction edge = LAdvance actor -> (tag : RuleTag) -> transitionTag edge = tag ->
  Either (tag = LIterTag) (tag = LFinishTag) -> Not (actor = root) ->
  R259HeadLicense packet (LAdvance actor) tag
r260LicenseAdvance {name} {key} {world} {error} {value} {protocol} {nameEq} {keyEq} {root} {component}
    packet actor {last} edge rest split action tag exact paper distinct =
  consume (activation paper) (o19EarlyLabels nameEq keyEq (LAdvance actor) (LAdvance actor)
    (transitionTag edge) tag Refl (sym exact)
    (r260AdvanceBeforePair protocol nameEq keyEq (cursorTrace (rootCursor packet))
      (actionBeforeState (actualOccurrence (rootSite packet))) (beforeActionOccurrence (actualOccurrence (rootSite packet)))
      (locatedTransition (actualOccurrence (rootSite packet))) edge rest (r260CursorPairSplit packet edge rest split)
      (cursorBundle (rootCursor packet)) root actor component (locatedAction (actualOccurrence (rootSite packet))) action
      (case paper of Left iter => Left (trans exact iter); Right finish => Right (trans exact finish)) distinct))
  where
    0 activation : Either (tag = LIterTag) (tag = LFinishTag) ->
      R259ActivationKind {name} {key} {world} {error} {value} (LAdvance actor) tag
    activation (Left same) = replace {p = R259ActivationKind (LAdvance actor)} (sym same) (R259Iter actor)
    activation (Right same) = replace {p = R259ActivationKind (LAdvance actor)} (sym same) (R259Finish actor)

    0 consume : R259ActivationKind {name} {key} {world} {error} {value} (LAdvance actor) tag ->
      CheckedEarlyApplication name key world error value nameEq keyEq
        (actionBeforeState (actualOccurrence (rootSite packet))) (LAdvance actor) tag ->
      R259HeadLicense packet (LAdvance actor) tag
    consume kind (MkCheckedEarlyApplication early checked) =
      MkR259HeadLicense last edge rest split action exact kind
        (\same => distinct (trans (sym (trans (o19TransitionActorOwner edge) (cong actionOwner action))) same))
        early checked
