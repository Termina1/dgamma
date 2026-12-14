module DGamma.L2R59ExtendAttachedMember

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R33LeafBlocks

import DGamma.L2R39ExtendedWindow

%default total
%unbound_implicits off

||| Actually transport an attached bundle membership, including its local
||| core/bundle split, physical offset and both bounds. Extending the
||| later tape retains the exact occurrence and does not invent a member.
export
0 extendAttachedMember : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {0 action : Action name key value world error} -> {0 ordinal : Nat} ->
  {0 start, cut, end : SystemState name key value world error} -> {0 past : Transitions start cut} ->
  (old : AttachedBundleOccurrence name key world error value ne ke past action ordinal) ->
  (extra : Transitions cut end) ->
  (0 foreign : NoLifecycleBy (bundleActor old) extra) ->
  (0 active : supportedActiveAt @{ne} (bundleActor old) end = True) ->
  AttachedBundleOccurrence name key world error value ne ke (appendTransitions past extra) action ordinal
extendAttachedMember old extra foreign active = MkAttachedBundleOccurrence (bundleActor old)
  (extendLocatedWindow (containingBlock old) extra Refl foreign active)
  (coreEnd old) (memberCore old) (memberExtended old) (memberBundle old) (memberForced old)
  (memberSplit old) (bundleOccurrence old) (bundleOffset old) (offsetExact old)
  (memberOrdinal old) (memberLowerBound old) (memberUpperBound old)
