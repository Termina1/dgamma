module DGamma.L2R32PhysicalCuts

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Data.Nat

%default total
%unbound_implicits off

||| Facts indexed by BOTH the edge and its real prefix. Two equal labels,
||| or even two equal edge values at distinct positions, are not a cursor.
public export
data NativeCutFacts : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, current, final : SystemState name key value world error} ->
  (fact : {before, after : SystemState name key value world error} ->
    Transitions initial before -> Transition before after -> Type) ->
  Transitions initial current -> Transitions current final -> Type where
  NativeCutEnd : {name, key, world, error : Type} -> {value : key -> Type} ->
    {initial, current : SystemState name key value world error} -> {past : Transitions initial current} ->
    {fact : {before, after : SystemState name key value world error} ->
      Transitions initial before -> Transition before after -> Type} ->
    NativeCutFacts fact past NoTransitions
  NativeCutStep : {name, key, world, error : Type} -> {value : key -> Type} ->
    {initial, current, middle, final : SystemState name key value world error} ->
    {fact : {before, after : SystemState name key value world error} ->
      Transitions initial before -> Transition before after -> Type} ->
    {past : Transitions initial current} -> {edge : Transition current middle} -> {tail : Transitions middle final} ->
    (0 here : fact past edge) ->
    NativeCutFacts fact (appendTransitions past (MoreTransitions edge NoTransitions)) tail ->
    NativeCutFacts fact past (MoreTransitions edge tail)

export
0 appendNoTransitionsRight : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, final : SystemState name key value world error} -> (run : Transitions first final) ->
  appendTransitions run NoTransitions = run
appendNoTransitionsRight NoTransitions = Refl
appendNoTransitionsRight (MoreTransitions edge rest) = cong (MoreTransitions edge) (appendNoTransitionsRight rest)

||| Select the fact at an arbitrary authentic located action. Recursion is
||| on the native between-event prefix, not on equality or search of labels.
export
0 consumeNativeCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, current, final : SystemState name key value world error} ->
  (fact : {before, after : SystemState name key value world error} ->
    Transitions initial before -> Transition before after -> Type) ->
  (past : Transitions initial current) -> {tail : Transitions current final} ->
  (0 facts : NativeCutFacts fact past tail) -> {action : Action name key value world error} ->
  (occ : LocatedActionOccurrence action tail) ->
  fact (appendTransitions past (beforeActionOccurrence occ)) (locatedTransition occ)
consumeNativeCut fact past (NativeCutStep here _) (MkLocatedActionOccurrence before after NoTransitions edge later label split) =
  case split of
    Refl => replace {p = \run => fact run edge} (sym (appendNoTransitionsRight past)) here
consumeNativeCut fact past (NativeCutStep here remaining)
  (MkLocatedActionOccurrence before after (MoreTransitions earlier small) edge later label split) =
  case split of
    Refl => replace {p = \run => fact run edge} (appendTransitionsAssociative past (MoreTransitions earlier NoTransitions) small)
      (consumeNativeCut fact (appendTransitions past (MoreTransitions earlier NoTransitions)) remaining
        (MkLocatedActionOccurrence before after small edge later label Refl))
consumeNativeCut fact past NativeCutEnd (MkLocatedActionOccurrence before after NoTransitions edge later label split) = case split of Refl impossible
consumeNativeCut fact past NativeCutEnd (MkLocatedActionOccurrence before after (MoreTransitions earlier small) edge later label split) = case split of Refl impossible

||| The actual between-events prefix on the tail, indexed by the very
||| same located edge AND both outer/inner decompositions. Exact ordinals
||| follow by counting the split; no equality on labels passes for this.
public export
record NativeSuffixLocation
  (name, key, world, error : Type) (value : key -> Type)
  {initial, pivot, final : SystemState name key value world error}
  (past : Transitions initial pivot) (tail : Transitions pivot final)
  {action : Action name key value world error}
  (occ : LocatedActionOccurrence action (appendTransitions past tail)) where
  constructor MkNativeSuffixLocation
  between : Transitions pivot (actionBeforeState occ)
  0 prefixSplit : appendTransitions past between = beforeActionOccurrence occ
  0 suffixSplit : appendTransitions between (MoreTransitions (locatedTransition occ) (afterActionOccurrence occ)) = tail
