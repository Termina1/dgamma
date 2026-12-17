module DGamma.R264ReadCoreOccurrence

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R264CoreCell
import DGamma.R264CoreGrammarTail
import DGamma.R264ReadCoreHead
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow a particular native occurrence through checked core alignment.
||| No lookup by label can pick a different generation's control cell.
public export
0 r264ReadCoreOccurrence : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner : name) ->
  {first, final, before, next : SystemState name key value world error} ->
  {tape : Transitions first final} -> {edge : Transition before next} ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  ActorLifecycleCore nameEq owner tape -> OccursIn edge tape -> R264CoreCell nameEq keyEq owner edge
r264ReadCoreOccurrence nameEq keyEq owner aligned grammar OccursHere =
  r264ReadCoreHead nameEq keyEq owner aligned grammar
r264ReadCoreOccurrence nameEq keyEq owner (AlignedStep _ _ _ _ tail) grammar (OccursLater site) =
  r264ReadCoreOccurrence nameEq keyEq owner tail (r264CoreGrammarTail grammar) site
