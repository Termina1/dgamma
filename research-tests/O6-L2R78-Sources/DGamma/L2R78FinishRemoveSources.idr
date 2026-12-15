module DGamma.L2R78FinishRemoveSources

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
import DGamma.L2R78FinishRetireSources
import DGamma.L2R78Child5RetiredAtNativeEdge

%default total
%unbound_implicits off

||| Recover each actual Remove source from its own preceding checked
||| Retire; the root classification does not follow from the action alone.
export
0 finishRemoveSources :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  {three : MixedPacketRead actual (FS (FS FZ))} -> {two : MixedPacketRead actual (FS FZ)} ->
  (neighbors : FinishNeighbors three two) -> RetainedFinish (mixedCoreRest two) ->
  (lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    5 (registry (leftRetired neighbors)) = Just (retireFiber (freshFiber (smallComponent False) (ChildOf 2))),
   lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    5 (registry (rightRetired neighbors)) = Just (retireFiber (freshFiber (smallComponent False) (ChildOf 2))))
finishRemoveSources neighbors retained = case finishRetireSources neighbors retained of
  (left, right) =>
    (child5RetiredAtNativeEdge (retireLeft neighbors) (leftRetireLabel neighbors) (leftRetireTag neighbors) left,
     child5RetiredAtNativeEdge (retireRight neighbors) (rightRetireLabel neighbors) (rightRetireTag neighbors) right)
