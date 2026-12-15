module DGamma.R264CoreGrammarTail

import DGamma.Calculus
import DGamma.CP3
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 r264CoreGrammarTail : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {owner : name} ->
  {first, next, final : SystemState name key value world error} ->
  {edge : Transition first next} -> {rest : Transitions next final} ->
  ActorLifecycleCore nameEq owner (MoreTransitions edge rest) -> ActorLifecycleCore nameEq owner rest
r264CoreGrammarTail (CoreLifecycleStep _ _ _ _ tail) = tail
r264CoreGrammarTail (CoreYieldedRegistrationStep _ _ _ tail) = tail
r264CoreGrammarTail (CoreChildRetireStep _ _ _ _ _ _ _ tail) = tail
r264CoreGrammarTail (CoreChildRemoveStep _ _ _ _ _ _ _ tail) = tail
