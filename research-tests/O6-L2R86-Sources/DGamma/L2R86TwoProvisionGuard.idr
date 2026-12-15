module DGamma.L2R86TwoProvisionGuard

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R86ThreeProvisionGuard
import DGamma.L2R86OriginalFinishPlan
import DGamma.L2R86FinishProvisionGuard

%default total
%unbound_implicits off

||| Get the count-two permission by pulling the late Root's permission
||| behind the original Finish plan and the genuine original Retire/Remove.
export
0 twoProvisionGuard :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) -> (four : MixedPacketCut actual (FS (FS (FS FZ)))) ->
  provisionsDisjointFrom @{snd fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
    {value = \_ => Unit} (componentProvisions (passageComponent (reachedPassage actual)))
      (bindings (registry (oldFamily actual 2))) = True
twoProvisionGuard actual four = case originalFinishPlan (oldFamily actual) (passageOldPacket (reachedPassage actual)) of
  (_ ** (found, plan)) => finishProvisionGuard (fst fixtureDictionaries) (snd fixtureDictionaries) 2
    (componentProvisions (passageComponent (reachedPassage actual))) (oldFamily actual 2) (oldFamily actual 3)
    found plan (threeProvisionGuard actual four)
