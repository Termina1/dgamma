module DGamma.L2R69PrefixFactForLocated

import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R32PhysicalCuts
import DGamma.Metatheory
import Data.Nat

%default total
%unbound_implicits off

||| Read an occurrence on the left of the physical append boundary,
||| without reconstructing or comparing occurrence records across tapes.
export
0 prefixFactForLocated : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, current, pivot, final : SystemState name key value world error} ->
  (fact : {before, after : SystemState name key value world error} ->
    Transitions initial before -> Transition before after -> Type) ->
  (past : Transitions initial current) -> (left : Transitions current pivot) -> (right : Transitions pivot final) ->
  (0 facts : NativeCutFacts fact past left) -> {action : Action name key value world error} ->
  (occ : LocatedActionOccurrence action (appendTransitions left right)) ->
  (0 inLeft : LT (locatedActionOrdinal occ) (transitionCount left)) ->
  fact (appendTransitions past (beforeActionOccurrence occ)) (locatedTransition occ)
prefixFactForLocated fact past NoTransitions right NativeCutEnd occ inLeft = absurd inLeft
prefixFactForLocated fact past (MoreTransitions step rest) right (NativeCutStep here _)
  (MkLocatedActionOccurrence before after NoTransitions edge tail label split) inLeft =
  case split of
    Refl => replace {p = \run => fact run edge} (sym (appendNoTransitionsRight past)) here
prefixFactForLocated fact past (MoreTransitions step rest) right (NativeCutStep _ later)
  (MkLocatedActionOccurrence before after (MoreTransitions first small) edge tail label split) inLeft =
  case nativeLocationInSuffix (MoreTransitions step NoTransitions) (appendTransitions rest right)
    (MkLocatedActionOccurrence before after (MoreTransitions first small) edge tail label split) (LTESucc LTEZero) of
    MkNativeSuffixLocation between exact seen => replace {p = \run => fact run edge}
      (trans (appendTransitionsAssociative past (MoreTransitions step NoTransitions) between)
        (cong (appendTransitions past) exact))
      (prefixFactForLocated fact (appendTransitions past (MoreTransitions step NoTransitions)) rest right later
        (MkLocatedActionOccurrence before after between edge tail label seen)
        (fromLteSucc (replace {p = \n => LT n (S (transitionCount rest))} (sym (cong transitionCount exact)) inLeft)))
