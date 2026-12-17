module DGamma.R273ReadPendingInterval

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R239PhysicalTail
import DGamma.R268AfterMeasured
import DGamma.R268BeforeMeasured
import DGamma.R268NativeCut
import DGamma.R273AlignedBegin
import DGamma.R273CutThrough
import DGamma.R273PendingInterval

%default total
%unbound_implicits off

||| Take only actual edges between the measured opening and the pending
||| input. Its own edge is the first cell of the right exterior.
public export
0 r273ReadPendingInterval : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner, root : name} ->
  {component : Component key value world error} -> {beginAt, pendingAt : Nat} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  (begin : R239MeasuredSite (LBegin owner) LBeginTag beginAt tape) ->
  (pending : R239MeasuredSite (OInsert root Root component) OInsertTag pendingAt tape) ->
  LT beginAt pendingAt -> AlignedTransitions name key world error value nameEq keyEq tape ->
  R273PendingInterval nameEq keyEq owner root component beginAt pendingAt pending
r273ReadPendingInterval {name} {key} {world} {error} {value} {nameEq} {keyEq} {owner} {root} {component}
    {beginAt} {pendingAt} {final} {tape}
    (MkR239MeasuredSite (MkLocatedActionOccurrence pre opened before edge rest looked split) count rule) pending order aligned =
  case r273AlignedBegin edge rest (snd (alignedAppendSplit before (MoreTransitions edge rest)
      (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym split) aligned))) looked rule of
    (opening ** (sameEdge, tailAligned)) =>
      case r273CutThrough (r268AfterMeasured (MkR239MeasuredSite (MkLocatedActionOccurrence pre opened before edge rest looked split) count rule))
          (r268BeforeMeasured pending) order of
        (width ** inner ** (endAt, sameEnd)) => assemble opening sameEdge tailAligned inner endAt sameEnd
  where
    0 assemble : (opening : BeginStep nameEq keyEq owner pre opened) -> beginTransition opening = edge ->
      AlignedTransitions name key world error value nameEq keyEq rest -> {width : Nat} ->
      (inner : R268NativeCut rest width) -> S beginAt + width = pendingAt ->
      the (state : SystemState name key value world error ** Transitions state final)
        (cutState inner ** cutBack inner) = (cutState (r268BeforeMeasured pending) ** cutBack (r268BeforeMeasured pending)) ->
      R273PendingInterval nameEq keyEq owner root component beginAt pendingAt pending
    assemble opening sameEdge tailAligned inner endAt sameEnd =
      MkR273PendingInterval pre opened (cutState inner) before opening (cutFront inner) (cutBack inner) count
        (trans (cong (S beginAt +) (cutWidth inner)) endAt) sameEnd
        (trans (cong2 (\first, tail => appendTransitions before (MoreTransitions first tail)) sameEdge (cutExact inner)) split)
        (fst (alignedAppendSplit (cutFront inner) (cutBack inner)
          (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym (cutExact inner)) tailAligned)))
