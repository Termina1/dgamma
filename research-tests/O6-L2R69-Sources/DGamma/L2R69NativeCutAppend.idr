module DGamma.L2R69NativeCutAppend

import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R32PhysicalCuts
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Compose facts on two checked native segments. The second segment
||| starts from the actual prefix formed by appending the first.
export
0 nativeCutAppend : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, current, pivot, final : SystemState name key value world error} ->
  (fact : {before, after : SystemState name key value world error} ->
    Transitions initial before -> Transition before after -> Type) ->
  (past : Transitions initial current) -> (left : Transitions current pivot) -> (right : Transitions pivot final) ->
  (0 before : NativeCutFacts fact past left) ->
  (0 after : NativeCutFacts fact (appendTransitions past left) right) ->
  NativeCutFacts fact past (appendTransitions left right)
nativeCutAppend fact past NoTransitions right NativeCutEnd after =
  replace {p = \run => NativeCutFacts fact run right} (appendNoTransitionsRight past) after
nativeCutAppend fact past (MoreTransitions step rest) right (NativeCutStep here earlier) after =
  NativeCutStep here
    (nativeCutAppend fact (appendTransitions past (MoreTransitions step NoTransitions)) rest right earlier
      (replace {p = \run => NativeCutFacts fact run right}
        (sym (appendTransitionsAssociative past (MoreTransitions step NoTransitions) rest)) after))
