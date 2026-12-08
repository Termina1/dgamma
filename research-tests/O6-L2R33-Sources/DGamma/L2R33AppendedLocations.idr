module DGamma.L2R33AppendedLocations

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R18ReleaseInterval
import DGamma.L2R32PhysicalCuts
import DGamma.L2R33LocatedPrefix
import Data.DPair
import Data.Nat

%default total
%unbound_implicits off

||| Tabulate native cursor facts in two physical segments. Old edges carry
||| their literal remainder to the pivot; new edges carry a lower ordinal
||| bound. Elimination uses the occurrence's native decomposition only.
export
0 classifyNativeAppend : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first, cut, end : SystemState name key value world error} ->
  (past : Transitions first cut) -> (tail : Transitions cut end) ->
  {0 action : Action name key value world error} ->
  (occ : LocatedActionOccurrence action (appendTransitions past tail)) ->
  Either (NativePrefixLocation past {tail = tail} occ) (LTE (transitionCount past) (locatedActionOrdinal occ))
classifyNativeAppend {name} {key} {world} {error} {value} {first} {cut} {end} past tail occ =
  case consumeNativeCut fact NoTransitions {tail = appendTransitions past tail} (before NoTransitions past Refl) occ of
    Left (remaining ** split) => Left (MkNativePrefixLocation remaining split)
    Right bound => Right bound
  where
    0 fact : {before, after : SystemState name key value world error} -> Transitions first before -> Transition before after -> Type
    fact {after} cursor edge = Either
      (remaining : Transitions after cut ** appendTransitions cursor (MoreTransitions edge remaining) = past)
      (LTE (transitionCount past) (transitionCount cursor))
    0 after : {0 current, finish : SystemState name key value world error} ->
      (cursor : Transitions first current) -> (later : Transitions current finish) ->
      (0 atCut : LTE (transitionCount past) (transitionCount cursor)) ->
      NativeCutFacts fact cursor later
    after cursor NoTransitions bound = NativeCutEnd
    after cursor (MoreTransitions step rest) bound = NativeCutStep (Right bound)
      (after (appendTransitions cursor (MoreTransitions step NoTransitions)) rest
        (replace {p = LTE (transitionCount past)} (sym (releaseAppendCount cursor (MoreTransitions step NoTransitions)))
          (transitive bound (lteAddRight (transitionCount cursor)))))
    0 before : {0 current : SystemState name key value world error} ->
      (cursor : Transitions first current) -> (remaining : Transitions current cut) ->
      (0 same : appendTransitions cursor remaining = past) -> NativeCutFacts fact cursor (appendTransitions remaining tail)
    before cursor NoTransitions same = after cursor tail
      (replace {p = \n => LTE n (transitionCount cursor)}
        (cong transitionCount (trans (sym (appendNoTransitionsRight cursor)) same)) reflexive)
    before cursor (MoreTransitions step rest) same = NativeCutStep (Left (rest ** same))
      (before (appendTransitions cursor (MoreTransitions step NoTransitions)) rest
        (trans (appendTransitionsAssociative cursor (MoreTransitions step NoTransitions) rest) same))
