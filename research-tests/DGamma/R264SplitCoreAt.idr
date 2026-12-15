module DGamma.R264SplitCoreAt

import DGamma.Calculus
import DGamma.CP3
import DGamma.R264CoreCut
import DGamma.R264CoreGrammarTail
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Take exactly the requested number of physical cells from the core.
||| The zero-width case shares the original core, not a reconstructed word.
public export
0 r264SplitCoreAt : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {owner : name} ->
  {first, boundary : SystemState name key value world error} ->
  (core : Transitions first boundary) -> ActorLifecycleCore nameEq owner core ->
  (width : Nat) -> LTE width (transitionCount core) -> R264CoreCut nameEq owner core width
r264SplitCoreAt {first} core grammar Z _ = MkR264CoreCut first NoTransitions core Refl Refl grammar
r264SplitCoreAt NoTransitions _ (S _) LTEZero impossible
r264SplitCoreAt (MoreTransitions edge rest) grammar (S width) (LTESucc bound) =
  case r264SplitCoreAt rest (r264CoreGrammarTail grammar) width bound of
    MkR264CoreCut inner front tail count split remainder =>
      MkR264CoreCut inner (MoreTransitions edge front) tail (cong S count)
        (cong (MoreTransitions edge) split) remainder
