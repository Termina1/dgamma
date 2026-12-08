module DGamma.L2R33LocatedPrefix

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R23ChainWord
import DGamma.L2R32LocatedWord
import Data.List
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat

%default total
%unbound_implicits off

||| For a location before the cut, the exact old prefix and edge are shared.
||| Only the remainder to the pivot is new; no action lookup is performed.
public export
record NativePrefixLocation {name, key, world, error : Type} {value : key -> Type}
  {0 first, cut, end : SystemState name key value world error}
  (0 past : Transitions first cut) {0 tail : Transitions cut end}
  {0 action : Action name key value world error}
  (0 occ : LocatedActionOccurrence action (appendTransitions past tail)) where
  constructor MkNativePrefixLocation
  untilCut : Transitions (actionAfterState occ) cut
  0 prefixDecomposition : appendTransitions (beforeActionOccurrence occ)
    (MoreTransitions (locatedTransition occ) untilCut) = past

||| Project the exact original located action with the same preceding trace,
||| states and edge; the ordinal is definitionally unchanged.
public export
prefixLocatedAction : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first, cut, end : SystemState name key value world error} ->
  {0 past : Transitions first cut} -> {0 tail : Transitions cut end} ->
  {0 action : Action name key value world error} ->
  (occ : LocatedActionOccurrence action (appendTransitions past tail)) ->
  NativePrefixLocation past {tail = tail} occ -> LocatedActionOccurrence action past
prefixLocatedAction occ location = MkLocatedActionOccurrence (actionBeforeState occ) (actionAfterState occ)
  (beforeActionOccurrence occ) (locatedTransition occ) (untilCut location) (locatedAction occ) (prefixDecomposition location)
