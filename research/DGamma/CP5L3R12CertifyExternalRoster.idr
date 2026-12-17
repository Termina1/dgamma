module DGamma.CP5L3R12CertifyExternalRoster

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R12ExternalHeadFlag
import DGamma.CP5L3R12ExternalInputWord
import DGamma.CP5L3R12ExternalRosterReadback
import DGamma.CP5L3R12ReflectExternalHead
import DGamma.CP5L3R12RootControlFlag
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Construct the native view of the independently observable roster.
||| Proof construction proceeds on arbitrary tapes; a fixture readback
||| can reduce only the proof-free observer in the conclusion.
public export
0 l3r12CertifyExternalRoster : {first, end : SystemState Nat Void (const Unit) Unit Void} ->
  (nameEq : DecEq Nat) -> (site : Nat) -> (tape : Transitions first end) ->
  L3R12ExternalInputWord nameEq site tape (l3r12ExternalRosterReadback nameEq site tape)
l3r12CertifyExternalRoster nameEq site NoTransitions = L3R12ExternalEnd
l3r12CertifyExternalRoster nameEq site (MoreTransitions {first} step rest) =
  consume (l3r12ExternalHeadFlag nameEq first (transitionAction step)) Refl
    (l3r12CertifyExternalRoster nameEq (S site) rest)
  where
    0 consume : (observed : Bool) -> (0 readback : l3r12ExternalHeadFlag nameEq first (transitionAction step) = observed) ->
      L3R12ExternalInputWord nameEq (S site) rest (l3r12ExternalRosterReadback nameEq (S site) rest) ->
      L3R12ExternalInputWord nameEq site (MoreTransitions step rest)
        (l3r12ExternalRosterReadback nameEq site (MoreTransitions step rest))
    consume True readback later = rewrite readback in
      L3R12ExternalKeep (transitionAction step) step rest (fst (l3r12ReflectExternalHead nameEq step) readback) Refl later
    consume False readback later = rewrite readback in
      L3R12ExternalSkip step rest
        (\root => case trans (sym readback) (snd (l3r12ReflectExternalHead nameEq step) root) of Refl impossible) later
