module DGamma.L2R99ObserveOriginalChild

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R93EmptyChildPayload
import DGamma.L2R93PacketActionForm
import DGamma.L2R93PacketEdge
import DGamma.L2R93PacketEdgeDictionaries
import DGamma.L2R93PacketExpectedTag
import DGamma.L2R93PacketPayload
import DGamma.L2R93PacketSlot
import DGamma.L2R99CheckedValueCongruence
import DGamma.L2R99OriginalChildObservation

%default total
%unbound_implicits off

||| Read the runtime action of one original edge; use ChildBirth evidence
||| only for its literal names, empty payload, and native rule tag.
export
observeOriginalChild : {0 a, b : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (edge : Transition a b) -> (0 seen : PacketEdge ChildBirth edge) -> OriginalChildObservation edge
observeOriginalChild {a} {b} (Fired ne ke op tag checked) seen = readAction op tag checked seen
  where
    0 ChildFacts : Action Nat Bool (\_ => Unit) Unit String -> Type
    ChildFacts (OInsert actor parent child) =
      (OInsert actor parent child = OInsert 5 (ChildOf 2) child, EmptyChildPayload child)
    ChildFacts _ = Void

    0 fromForm : {0 action : Action Nat Bool (\_ => Unit) Unit String} ->
      (0 form : PacketActionForm ChildBirth action) -> (0 payload : PacketPayload form) -> ChildFacts action
    fromForm ChildForm payload = (Refl, payload)

    0 fromEvidence : (0 edge : Transition a b) -> (0 ev : PacketEdge ChildBirth edge) ->
      (ChildFacts (transitionAction edge), transitionTag edge = OInsertTag)
    fromEvidence _ (SeenPacketEdge form payload tagEq) = (fromForm form payload, tagEq)

    readAction : (action : Action Nat Bool (\_ => Unit) Unit String) -> (firedTag : RuleTag) ->
      (0 actual : checkedApplyAction @{ne} @{ke} action a = Just (firedTag, b)) ->
      (0 ev : PacketEdge ChildBirth (Fired {before = a} {afterState = b} ne ke action firedTag actual)) ->
      OriginalChildObservation (Fired {before = a} {afterState = b} ne ke action firedTag actual)
    readAction (OInsert actor parent child) firedTag actual ev =
      SawOriginalChild child (fst (fst facts)) (snd facts) (snd (fst facts))
        (checkedValueCongruence (\action => checkedApplyAction @{ne} @{ke} action a)
          (fst (fst facts)) (snd facts) actual)
      where
        0 facts : (ChildFacts (OInsert actor parent child), firedTag = OInsertTag)
        facts = fromEvidence (Fired {before = a} {afterState = b} ne ke (OInsert actor parent child) firedTag actual) ev
    readAction (ORetire n) t p ev = void (fst (fromEvidence (Fired {before = a} {afterState = b} ne ke (ORetire n) t p) ev))
    readAction (ORemove n) t p ev = void (fst (fromEvidence (Fired {before = a} {afterState = b} ne ke (ORemove n) t p) ev))
    readAction (LBegin n) t p ev = void (fst (fromEvidence (Fired {before = a} {afterState = b} ne ke (LBegin n) t p) ev))
    readAction (LAdvance n) t p ev = void (fst (fromEvidence (Fired {before = a} {afterState = b} ne ke (LAdvance n) t p) ev))
    readAction (LDivert n) t p ev = void (fst (fromEvidence (Fired {before = a} {afterState = b} ne ke (LDivert n) t p) ev))
    readAction (LLeave n) t p ev = void (fst (fromEvidence (Fired {before = a} {afterState = b} ne ke (LLeave n) t p) ev))
    readAction (LUnload n) t p ev = void (fst (fromEvidence (Fired {before = a} {afterState = b} ne ke (LUnload n) t p) ev))
