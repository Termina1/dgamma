module DGamma.L2R66AppendNoLifecycle

import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP3

%default total
%unbound_implicits off

||| Compose this specific lifecycle exclusion across adjacent native tapes.
export
0 appendNoLifecycle : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, cut, last : SystemState name key value world error} -> {actor : name} ->
  {left : Transitions first cut} -> {right : Transitions cut last} ->
  NoLifecycleBy actor left -> NoLifecycleBy actor right -> NoLifecycleBy actor (appendTransitions left right)
appendNoLifecycle NoLifecycleByEnd suffix = suffix
appendNoLifecycle {right} (NoLifecycleByStep edge rest notOwned tail) suffix =
  NoLifecycleByStep edge (appendTransitions rest right) notOwned (appendNoLifecycle tail suffix)
