module DGamma.L2R100NativeSuffixReplay

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP4RuntimeBindings
import DGamma.L2R100SuffixRequest

%default total
%unbound_implicits off

||| Replay the original continuation up to its first unsupported request.
||| Every advanced node contains the reached checked edge and its original
||| peer. Rejection retains the actual unsupported head and untouched rest.
public export
data NativeSuffixReplay : {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (0 original : Transitions a z) -> (0 current : SystemState Nat Bool (\_ => Unit) Unit String) -> Type where
  SuffixComplete : {0 old : SystemState Nat Bool (\_ => Unit) Unit String} ->
    (current : SystemState Nat Bool (\_ => Unit) Unit String) ->
    (0 same : runtimeSnapshot old = runtimeSnapshot current) ->
    (0 valid : (ne : DecEq Nat) -> (ke : DecEq Bool) -> registryWellFormed @{ne} @{ke} current = True) ->
    NativeSuffixReplay (NoTransitions {state = old}) current
  SuffixUnsupported : {0 a, b, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
    (oldEdge : Transition a b) -> (oldTail : Transitions b z) ->
    (currentState : SystemState Nat Bool (\_ => Unit) Unit String) ->
    (0 same : runtimeSnapshot a = runtimeSnapshot currentState) ->
    (0 refused : Not (SuffixRequest (transitionAction oldEdge) (transitionTag oldEdge))) ->
    NativeSuffixReplay (MoreTransitions oldEdge oldTail) currentState
  SuffixAdvanced : {0 a, b, z, current : SystemState Nat Bool (\_ => Unit) Unit String} ->
    (oldEdge : Transition a b) -> (oldTail : Transitions b z) ->
    (0 grammar : SuffixRequest (transitionAction oldEdge) (transitionTag oldEdge)) ->
    (nextState : SystemState Nat Bool (\_ => Unit) Unit String) ->
    (newEdge : Transition current nextState) ->
    (0 sameAction : transitionAction oldEdge = transitionAction newEdge) ->
    (0 sameTag : transitionTag oldEdge = transitionTag newEdge) ->
    (0 sameSource : runtimeSnapshot a = runtimeSnapshot current) ->
    (0 sameTarget : runtimeSnapshot b = runtimeSnapshot nextState) ->
    NativeSuffixReplay oldTail nextState ->
    NativeSuffixReplay (MoreTransitions oldEdge oldTail) current
