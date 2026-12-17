module DGamma.L2R78FinishPairedRetire

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R13PacketEndpointTransport
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R72RestoredPassage
import DGamma.L2R78FinishNeighbors
import DGamma.L2R78RetainedFinish
import DGamma.L2R77Child5RetireInternal
import DGamma.L2R77NativeChildRetireSnapshot
import DGamma.L2R78FinishLocalSquare
import DGamma.L2R78FinishRetireSources

%default total
%unbound_implicits off

||| Execute neither Retire again. Invert both native checked equations
||| with the actual ChildOf 2 rows. The R77 adapter explicitly aligns
||| each name lookup and replacement with the fixture decision convention.
export
0 finishPairedRetire :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  {three : MixedPacketRead actual (FS (FS FZ))} -> {two : MixedPacketRead actual (FS FZ)} ->
  (neighbors : FinishNeighbors three two) -> RetainedFinish (mixedCoreRest two) ->
  (runtimeSnapshot (leftRetired neighbors) = runtimeSnapshot (rightRetired neighbors),
   Not (RootOrchestrationStep (fst fixtureDictionaries) (retireLeft neighbors)),
   Not (RootOrchestrationStep (fst fixtureDictionaries) (retireRight neighbors)))
finishPairedRetire neighbors retained = case finishRetireSources neighbors retained of
  (left, right) =>
    (trans (nativeChildRetireSnapshot (retireLeft neighbors) (leftRetireLabel neighbors) left)
      (trans (cong retire (finishLocalSquare neighbors retained))
        (sym (nativeChildRetireSnapshot (retireRight neighbors) (rightRetireLabel neighbors) right))),
     child5RetireInternal (retireLeft neighbors) (leftRetireLabel neighbors) left,
     child5RetireInternal (retireRight neighbors) (rightRetireLabel neighbors) right)
  where
    0 retire : RuntimeSnapshot Nat Bool Unit String (\_ => Unit) -> RuntimeSnapshot Nat Bool Unit String (\_ => Unit)
    retire (MkRuntimeSnapshot ambient rows) = MkRuntimeSnapshot ambient
      (replaceEntries @{fst fixtureDictionaries} 5 (retireFiber (freshFiber (smallComponent False) (ChildOf 2))) rows)
