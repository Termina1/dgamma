module DGamma.CP5L3R33ReplaceRecoveryTail

import DGamma.Calculus
import DGamma.CP3

%default total
%unbound_implicits off

||| Restrict a genuine exclusion to the common native prefix, and then
||| continue using the replacement suffix's own non-recovery evidence.
public export
0 l3r33ReplaceRecoveryTail : {first, cut, endL, endR : SystemState Nat Void (const Unit) Unit Void} ->
  {parent : Nat} -> (prior : Transitions first cut) ->
  (oldTail : Transitions cut endL) -> (newTail : Transitions cut endR) ->
  NoParentRecovery parent (appendTransitions prior oldTail) -> NoParentRecovery parent newTail ->
  NoParentRecovery parent (appendTransitions prior newTail)
l3r33ReplaceRecoveryTail NoTransitions _ _ _ safe = safe
l3r33ReplaceRecoveryTail (MoreTransitions step rest) oldTail newTail (NoParentRecoveryStep _ _ safe later) right =
  NoParentRecoveryStep step (appendTransitions rest newTail) safe (l3r33ReplaceRecoveryTail rest oldTail newTail later right)
