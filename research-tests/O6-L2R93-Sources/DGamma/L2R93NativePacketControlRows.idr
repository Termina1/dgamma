module DGamma.L2R93NativePacketControlRows

import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.L2R93EmptyChildPayload
import DGamma.L2R93CheckedChildBirthLookup
import DGamma.L2R93ForeignPacketLookup
import DGamma.L2R93CheckedChildRetireLookup
import DGamma.L2R93NativePacketRead

%default total
%unbound_implicits off

||| For a checked tape of this shape both rows must match. In particular
||| they are not extra acceptance tests or evaluator refusal branches.
export
0 nativePacketControlRows : (ni, nb, nf, nt, nr : DecEq Nat) -> (ki, kb, kf, kt, kr : DecEq Bool) ->
  (a, b, c, d, e, z : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (child : Component Bool (\_ => Unit) Unit String) -> (0 empty : EmptyChildPayload child) ->
  (0 birth : checkedApplyAction @{ni} @{ki} (OInsert 5 (ChildOf 2) child) a = Just (OInsertTag, b)) ->
  (0 begin : checkedApplyAction @{nb} @{kb} (LBegin 2) b = Just (LBeginTag, c)) ->
  (0 finish : checkedApplyAction @{nf} @{kf} (LAdvance 2) c = Just (LFinishTag, d)) ->
  (0 retire : checkedApplyAction @{nt} @{kt} (ORetire 5) d = Just (ORetireTag, e)) ->
  (0 remove : checkedApplyAction @{nr} @{kr} (ORemove 5) e = Just (ORemoveTag, z)) ->
  NativePacketRead {a} {z} (MoreTransitions (Fired {before = a} {afterState = b} ni ki (OInsert 5 (ChildOf 2) child) OInsertTag birth)
    (MoreTransitions (Fired {before = b} {afterState = c} nb kb (LBegin 2) LBeginTag begin)
      (MoreTransitions (Fired {before = c} {afterState = d} nf kf (LAdvance 2) LFinishTag finish)
        (MoreTransitions (Fired {before = d} {afterState = e} nt kt (ORetire 5) ORetireTag retire)
          (MoreTransitions (Fired {before = e} {afterState = z} nr kr (ORemove 5) ORemoveTag remove) NoTransitions)))))
nativePacketControlRows ni nb nf nt nr ki kb kf kt kr a b c d e z child empty birth begin finish retire remove =
  ReadNativePacket empty birth begin finish retire remove atRetire (checkedChildRetireLookup nt nr kt fresh d e atRetire retire)
  where
    fresh : Fiber Nat Bool (\_ => Unit) Unit String
    fresh = freshFiber child (ChildOf 2)

    0 atRetire : lookupFiber @{nt} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      5 (registry d) = Just fresh
    atRetire = trans (foreignPacketLookup nf nt kf (LAdvance 2) LFinishTag c d fresh (\same => case same of Refl impossible) finish)
      (trans (foreignPacketLookup nb nt kb (LBegin 2) LBeginTag b c fresh (\same => case same of Refl impossible) begin)
        (checkedChildBirthLookup ni nt ki child a b birth))
