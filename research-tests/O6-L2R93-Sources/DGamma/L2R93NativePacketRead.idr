module DGamma.L2R93NativePacketRead

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R93EmptyChildPayload

%default total
%unbound_implicits off

||| One dependent reading of the literal tape, including the original
||| five dictionary pairs, exact checked equations and two control lookups.
public export
data NativePacketRead : {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} -> (0 tape : Transitions a z) -> Type where
  ReadNativePacket : {0 a, b, c, d, e, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
    {0 ni, nb, nf, nt, nr : DecEq Nat} -> {0 ki, kb, kf, kt, kr : DecEq Bool} ->
    {0 child : Component Bool (\_ => Unit) Unit String} ->
    (0 empty : EmptyChildPayload child) ->
    (0 birth : checkedApplyAction @{ni} @{ki} (OInsert 5 (ChildOf 2) child) a = Just (OInsertTag, b)) ->
    (0 begin : checkedApplyAction @{nb} @{kb} (LBegin 2) b = Just (LBeginTag, c)) ->
    (0 finish : checkedApplyAction @{nf} @{kf} (LAdvance 2) c = Just (LFinishTag, d)) ->
    (0 retire : checkedApplyAction @{nt} @{kt} (ORetire 5) d = Just (ORetireTag, e)) ->
    (0 remove : checkedApplyAction @{nr} @{kr} (ORemove 5) e = Just (ORemoveTag, z)) ->
    (0 atRetire : lookupFiber @{nt} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      5 (registry d) = Just (freshFiber child (ChildOf 2))) ->
    (0 atRemove : lookupFiber @{nr} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      5 (registry e) = Just (retireFiber (freshFiber child (ChildOf 2)))) ->
    NativePacketRead {a} {z} (MoreTransitions (Fired {before = a} {afterState = b} ni ki (OInsert 5 (ChildOf 2) child) OInsertTag birth)
      (MoreTransitions (Fired {before = b} {afterState = c} nb kb (LBegin 2) LBeginTag begin)
        (MoreTransitions (Fired {before = c} {afterState = d} nf kf (LAdvance 2) LFinishTag finish)
          (MoreTransitions (Fired {before = d} {afterState = e} nt kt (ORetire 5) ORetireTag retire)
            (MoreTransitions (Fired {before = e} {afterState = z} nr kr (ORemove 5) ORemoveTag remove) NoTransitions)))))
