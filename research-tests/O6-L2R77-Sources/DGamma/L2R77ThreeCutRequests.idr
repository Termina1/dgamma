module DGamma.L2R77ThreeCutRequests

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
import DGamma.L2R77ThreeCutResidual
import DGamma.L2R75NativeRequests
import DGamma.L2R76NativePacketRemove
import DGamma.L2R77NativePacketRetire

%default total
%unbound_implicits off

||| The actual residual tape has precisely this two requests. This
||| is a consequence of the indexed spine inversion, not its substitute.
export
0 threeCutRequests : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  (cut : MixedPacketCut actual (FS (FS FZ))) ->
  nativeRequests (segmentRight cut) = [(ORetire 5, ORetireTag), (ORemove 5, ORemoveTag)]
threeCutRequests actual cut = cong (\(_ ** tail) => nativeRequests tail) (threeCutResidual actual cut)
