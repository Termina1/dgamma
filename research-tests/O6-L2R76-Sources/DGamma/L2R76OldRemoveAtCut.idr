module DGamma.L2R76OldRemoveAtCut

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R76FourCutRemove
import DGamma.L2R76FourCutRemoveStep
import DGamma.L2R76NativePacketRemove

%default total
%unbound_implicits off

||| The old residual spine equals the same checked Remove expressed from
||| the exact retained source, not a fresh execution of Remove.
export
0 oldRemoveAtCut : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  (cut : MixedPacketCut actual (FS (FS (FS FZ)))) ->
  segmentRight cut = MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
    (ORemove 5) ORemoveTag (fourCutRemoveStep actual cut)) NoTransitions
oldRemoveAtCut actual cut = replace {p = checkedSingleton}
  (sym (fourCutRemove actual cut)) canonical (fourCutRemoveStep actual cut)
  where
    0 checkedSingleton : (mid : SystemState Nat Bool (\_ => Unit) Unit String ** Transitions mid (oldFamily actual 5)) -> Type
    checkedSingleton (mid ** residual) =
      (0 ran : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
        (ORemove 5) mid = Just (ORemoveTag, oldFamily actual 5)) ->
      residual = MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
        (ORemove 5) ORemoveTag ran) NoTransitions

    0 sameEquation : {a : Type} -> {x, y : a} -> (0 p, q : x = y) -> p = q
    sameEquation Refl Refl = Refl

    0 canonical : checkedSingleton (oldFamily actual 4 **
      MoreTransitions (packetRemove (oldFamily actual) (passageOldPacket (reachedPassage actual))) NoTransitions)
    canonical ran = cong (\p => MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
      (ORemove 5) ORemoveTag p) NoTransitions) (sameEquation (removeEdge (passageOldPacket (reachedPassage actual))) ran)
