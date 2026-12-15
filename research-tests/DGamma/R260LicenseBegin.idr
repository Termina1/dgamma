module DGamma.R260LicenseBegin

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
import DGamma.R260BeginBeforePair
import DGamma.R260CursorPairSplit
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| License the foreign Begin read at the reached root's actual sealed head.
public export
0 r260LicenseBegin : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
  (packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position) ->
  (actor : name) -> {last : SystemState name key value world error} ->
  (edge : Transition (actionAfterState (actualOccurrence (rootSite packet))) last) ->
  (rest : Transitions last (cursorFinal (rootCursor packet))) ->
  MoreTransitions edge rest = afterActionOccurrence (actualOccurrence (rootSite packet)) ->
  transitionAction edge = LBegin actor -> transitionTag edge = LBeginTag -> Not (actor = root) ->
  R259HeadLicense packet (LBegin actor) LBeginTag
r260LicenseBegin {name} {key} {world} {error} {value} {protocol} {nameEq} {keyEq} {root} {component}
    packet actor {last} edge rest split action tag distinct =
  consume (r260BeginBeforePair protocol nameEq keyEq (cursorTrace (rootCursor packet))
    (actionBeforeState (actualOccurrence (rootSite packet))) (beforeActionOccurrence (actualOccurrence (rootSite packet)))
    (locatedTransition (actualOccurrence (rootSite packet))) edge rest (r260CursorPairSplit packet edge rest split)
    (cursorBundle (rootCursor packet)) root actor component (locatedAction (actualOccurrence (rootSite packet))) action tag distinct)
  where
    0 consume : CheckedEarlyApplication name key world error value nameEq keyEq
      (actionBeforeState (actualOccurrence (rootSite packet))) (LBegin actor) LBeginTag ->
      R259HeadLicense packet (LBegin actor) LBeginTag
    consume (MkCheckedEarlyApplication early checked) =
      MkR259HeadLicense last edge rest split action tag (R259Begin actor)
        (\same => distinct (trans (sym (trans (o19TransitionActorOwner edge) (cong actionOwner action))) same))
        early checked
