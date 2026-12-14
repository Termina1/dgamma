module DGamma.R247LifecycleWord

import DGamma.Calculus
import DGamma.R247LifecycleMark
import Decidable.Equality

%default total
%unbound_implicits off

||| One mark per physical cell. Nothing is orchestration; Just True is
||| selected lifecycle; Just False is foreign lifecycle.
public export
0 r247LifecycleWord :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (selected : name) ->
  {first, end : SystemState name key value world error} ->
  Transitions first end -> List (Maybe Bool)
r247LifecycleWord nameEq selected NoTransitions = []
r247LifecycleWord nameEq selected (MoreTransitions step rest) =
  r247LifecycleMark nameEq selected step :: r247LifecycleWord nameEq selected rest
