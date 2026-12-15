module DGamma.L2R80YieldOrderedRows

import Data.List
import Data.Fin
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75MixedPacketRead
import DGamma.L2R80OldYieldCheck
import DGamma.L2R80TwoInsertRows

%default total
%unbound_implicits off

||| Read both actual Begin-source orders. The original base is identical,
||| but the fresh Root and Child occupy opposite ordered head positions.
export
0 yieldOrderedRows :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (one : MixedPacketRead actual FZ) ->
  (bindings (registry (mixedInserted one)) =
    Bind (passageRoot (reachedPassage actual)) (freshFiber (passageComponent (reachedPassage actual)) Root) ::
    Bind 5 (freshFiber (smallComponent False) (ChildOf 2)) :: bindings (registry (oldFamily actual 0)),
   bindings (registry (newFamily actual 1)) =
    Bind 5 (freshFiber (smallComponent False) (ChildOf 2)) ::
    Bind (passageRoot (reachedPassage actual)) (freshFiber (passageComponent (reachedPassage actual)) Root) ::
    bindings (registry (oldFamily actual 0)))
yieldOrderedRows {actual} one =
  (twoInsertRows (fst fixtureDictionaries) (snd fixtureDictionaries) 5 (passageRoot (reachedPassage actual))
    (ChildOf 2) Root (smallComponent False) (passageComponent (reachedPassage actual))
    (oldFamily actual 0) (segmentState (mixedCut one)) (mixedInserted one) (oldYieldCheck actual (mixedCut one)) (mixedRootCheck one),
   twoInsertRows (fst fixtureDictionaries) (snd fixtureDictionaries) (passageRoot (reachedPassage actual)) 5
    Root (ChildOf 2) (passageComponent (reachedPassage actual)) (smallComponent False)
    (oldFamily actual 0) (newFamily actual 0) (newFamily actual 1)
    (passageEarlyRoot (reachedPassage actual)) (insertEdge (passageNewPacket (reachedPassage actual))))
