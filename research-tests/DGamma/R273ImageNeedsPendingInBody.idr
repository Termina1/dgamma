module DGamma.R273ImageNeedsPendingInBody

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.R269LocateSegment
import DGamma.R272BlockBodySplit
import DGamma.R272OwnerLifeBlockBounds
import DGamma.R273RangeUpper

%default total
%unbound_implicits off

||| A complete block covering a post-pending image coordinate must
||| contain the pending edge in its body: its actual owner Begin is
||| earlier, and a native block covers every intervening physical cell.
public export
0 r273ImageNeedsPendingInBody : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner, root : name} -> {component : Component key value world error} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner tape) ->
  (opening : LocatedActionOccurrence (LBegin owner) tape) ->
  (pending : LocatedActionOccurrence (OInsert root Root component) tape) ->
  LT (locatedActionOrdinal opening) (locatedActionOrdinal pending) ->
  (position, imageAt : Nat) -> LT (locatedActionOrdinal pending) imageAt ->
  LT position (actorBlockTransitionCount block) -> transitionCount (traceBeforeBlock block) + position = imageAt ->
  (local : LocatedActionOccurrence (OInsert root Root component) (blockBody block) **
    locatedActionOrdinal pending = transitionCount (prefixToBlockOpening block) + locatedActionOrdinal local)
r273ImageNeedsPendingInBody block opening pending opensFirst position imageAt pastPending inside exact =
  r269LocateSegment (prefixToBlockOpening block) (blockBody block) (traceAfterBlock block) (r272BlockBodySplit block) pending
    (replace {p = \at => LTE at (locatedActionOrdinal pending)}
      (sym (transitionPrefixLength (traceBeforeBlock block) (beginTransition (blockOpening block))))
      (transitive (LTESucc (fst (r272OwnerLifeBlockBounds block opening Refl Refl))) opensFirst))
    (transitive pastPending (lteSuccLeft (r273RangeUpper block position imageAt inside exact)))
