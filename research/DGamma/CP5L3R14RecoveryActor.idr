module DGamma.CP5L3R14RecoveryActor

import DGamma.Calculus

%default total
%unbound_implicits off

||| Read only the actor of an actual recovery edge. LAdvance is recovery
||| at its Divert/Raise tags, not at successful Iter/Finish tags.
public export
l3r14RecoveryActor : {name, key, world, error : Type} -> {value : key -> Type} ->
  Action name key value world error -> RuleTag -> Maybe name
l3r14RecoveryActor (LLeave actor) _ = Just actor
l3r14RecoveryActor (LDivert actor) _ = Just actor
l3r14RecoveryActor (LAdvance actor) LDivertTag = Just actor
l3r14RecoveryActor (LAdvance actor) LRaiseTag = Just actor
l3r14RecoveryActor _ _ = Nothing
