module DGamma.L2R76FourCutRequests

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
import DGamma.L2R76FourCutRemove
import DGamma.L2R75NativeRequests
import DGamma.L2R76NativePacketRemove

%default total
%unbound_implicits off

||| The actual residual tape has precisely this singleton request. This
||| is a consequence of the indexed spine inversion, not its substitute.
export
0 fourCutRequests : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  (cut : MixedPacketCut actual (FS (FS (FS FZ)))) ->
  nativeRequests (segmentRight cut) = [(ORemove 5, ORemoveTag)]
fourCutRequests actual cut = cong (\(_ ** tail) => nativeRequests tail) (fourCutRemove actual cut)
