module DGamma.R263AppendClear

import DGamma.Calculus
import DGamma.CP3

%default total
%unbound_implicits off

||| Concatenate two separately justified lifecycle-clear segments.
public export
0 r263AppendClear : {name, key, world, error : Type} -> {value : key -> Type} ->
  {owner : name} -> {first, middle, final : SystemState name key value world error} ->
  {front : Transitions first middle} -> (back : Transitions middle final) ->
  NoLifecycleBy owner front -> NoLifecycleBy owner back -> NoLifecycleBy owner (appendTransitions front back)
r263AppendClear back NoLifecycleByEnd after = after
r263AppendClear back (NoLifecycleByStep edge rest skip before) after =
  NoLifecycleByStep edge (appendTransitions rest back) skip (r263AppendClear back before after)
