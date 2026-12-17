module DGamma.L2R79OneCutRequests

import Data.DPair
import Data.Fin
import Data.List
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
import DGamma.L2R79OneCutResidual
import DGamma.L2R75NativeRequests
import DGamma.L2R76NativePacketRemove
import DGamma.L2R77NativePacketRetire

import DGamma.L2R78NativePacketFinish
import DGamma.L2R79NativePacketBegin

%default total
%unbound_implicits off

||| The actual residual tape has precisely this three requests. This
||| is a consequence of the indexed spine inversion, not its substitute.
export
0 oneCutRequests : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  (cut : MixedPacketCut actual FZ) ->
  nativeRequests (segmentRight cut) = [(LBegin 2, LBeginTag), (LAdvance 2, LFinishTag), (ORetire 5, ORetireTag), (ORemove 5, ORemoveTag)]
oneCutRequests actual cut = cong (\(_ ** tail) => nativeRequests tail) (oneCutResidual actual cut)
