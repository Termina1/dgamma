module DGamma.R273PendingOtherOwnerRejectsImage

import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19SurfaceSpike
import DGamma.R273BodyOccurrenceRange
import DGamma.R273ImageNeedsPendingInBody

%default total
%unbound_implicits off

||| On one authoritative operational decomposition, a pending edge
||| already in the other ordered owner's range cannot also enter this
||| owner's range as a bridge to the mapped image.
public export
0 r273PendingOtherOwnerRejectsImage : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner, other, root : name} -> {component : Component key value world error} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} -> {order : List name} ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq order tape) ->
  (inOwner : Elem owner order) -> (inOther : Elem other order) -> Either (BeforeIn owner other order) (BeforeIn other owner order) ->
  (opening : LocatedActionOccurrence (LBegin owner) tape) -> (pending : LocatedActionOccurrence (OInsert root Root component) tape) ->
  LT (locatedActionOrdinal opening) (locatedActionOrdinal pending) ->
  (otherPosition : Nat) -> LT otherPosition (actorBlockTransitionCount (decomposedBlock blocks other inOther)) ->
  transitionCount (traceBeforeBlock (decomposedBlock blocks other inOther)) + otherPosition = locatedActionOrdinal pending ->
  (imagePosition, imageAt : Nat) -> LT (locatedActionOrdinal pending) imageAt ->
  LT imagePosition (actorBlockTransitionCount (decomposedBlock blocks owner inOwner)) ->
  transitionCount (traceBeforeBlock (decomposedBlock blocks owner inOwner)) + imagePosition = imageAt -> Void
r273PendingOtherOwnerRejectsImage {owner} {other} blocks inOwner inOther order opening pending afterOpening
    otherPosition inOtherRange otherExact imagePosition imageAt pastPending inOwnerRange imageExact =
  case r273ImageNeedsPendingInBody (decomposedBlock blocks owner inOwner) opening pending afterOpening
      imagePosition imageAt pastPending inOwnerRange imageExact of
    (local ** localAt) => case r273BodyOccurrenceRange (decomposedBlock blocks owner inOwner)
        (locatedActionOrdinal pending) local localAt of
      (ownerPosition ** (ownerBound, ownerExact)) => case order of
        Left ownerFirst => decomposedOrderedBlockRangesDisjoint blocks owner other inOwner inOther ownerFirst
          ownerPosition otherPosition ownerBound inOtherRange (trans ownerExact (sym otherExact))
        Right otherFirst => decomposedOrderedBlockRangesDisjoint blocks other owner inOther inOwner otherFirst
          otherPosition ownerPosition inOtherRange ownerBound (trans otherExact (sym ownerExact))
