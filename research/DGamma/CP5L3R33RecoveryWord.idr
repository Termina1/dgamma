module DGamma.CP5L3R33RecoveryWord

import DGamma.Calculus
import DGamma.CP5L3R14RecoveryActor

%default total
%unbound_implicits off

||| Outcome-sensitive recovery observations on the actual native suffix.
public export
l3r33RecoveryWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first, end : SystemState name key value world error} -> Transitions first end -> List (Maybe name)
l3r33RecoveryWord NoTransitions = []
l3r33RecoveryWord (MoreTransitions (Fired _ _ action tag _) rest) =
  l3r14RecoveryActor action tag :: l3r33RecoveryWord rest
