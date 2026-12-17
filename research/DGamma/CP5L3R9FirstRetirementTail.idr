module DGamma.CP5L3R9FirstRetirementTail

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R9FirstRetirement
import DGamma.CP5RawClosingRankSpike
import DGamma.Metatheory
import Data.Nat

%default total
%unbound_implicits off

||| Lift either outcome of the tail scan past one skipped physical edge.
export
l3r9FirstRetirementTail :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, middle, finalState : SystemState name key value world error} ->
  (step : Transition initial middle) -> (rest : Transitions middle finalState) ->
  (selected : name) -> (cut, tailCut : Nat) ->
  (skipHead : LTE cut Z ->
    rawClosingActionAt name key world error value Z (MoreTransitions step rest) = Just (ORetire selected) -> Void) ->
  (enterTail : (other : Nat) -> LTE cut (S other) -> LTE tailCut other) ->
  (0 leaveTail : (other : Nat) -> LTE tailCut other -> LTE cut (S other)) ->
  Either ((other : Nat) -> LTE tailCut other ->
    rawClosingActionAt name key world error value other rest = Just (ORetire selected) -> Void)
    (L3R9FirstRetirement selected tailCut rest) ->
  Either ((other : Nat) -> LTE cut other ->
    rawClosingActionAt name key world error value other (MoreTransitions step rest) = Just (ORetire selected) -> Void)
    (L3R9FirstRetirement selected cut (MoreTransitions step rest))
l3r9FirstRetirementTail step rest selected cut tailCut skipHead enterTail leaveTail (Left absent) =
  Left (\other, allowed, observed => case other of
    Z => skipHead allowed observed
    S prior => absent prior (enterTail prior allowed) observed)
l3r9FirstRetirementTail step rest selected cut tailCut skipHead enterTail leaveTail
  (Right (MkL3R9FirstRetirement earlier allowed observed first)) =
  Right (MkL3R9FirstRetirement (S earlier) (leaveTail earlier allowed) observed
    (\other, eligible, found => case other of
      Z => void (skipHead eligible found)
      S prior => LTESucc (first prior (enterTail prior eligible) found)))
