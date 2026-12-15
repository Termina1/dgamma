module DGamma.R251NativeBlocks

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19SurfaceSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R250PairedTape
import DGamma.R251SerialTiling
import DGamma.R251SerialDecomposition
import DGamma.R251RootLeading
import DGamma.R251NativeAfterRoots
import DGamma.R251NativeTiling
import DGamma.R251NativeStitchExact
import DGamma.R251NativeCoverage
import DGamma.R251NativeRosterUnique
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Genuine full nominal decompositions at the two original R250 indices.
||| The all-pairs fields come from the serial gap fold, not old window reads.
public export
0 r251NativeBlocks : (side : Bool) ->
  ActorBlockDecomposition Nat R45Key Unit String R45Value r45NameEq r45KeyEq
    (if side then [0,3,2,1] else [0,3,1,2]) (r250PairedTape side)
r251NativeBlocks False = r251SerialDecomposition (r251NativeTiling False) (r250PairedTape False)
  (r251NativeStitchExact False) (r251NativeRosterUnique False) (r251NativeCoverage False)
r251NativeBlocks True = r251SerialDecomposition (r251NativeTiling True) (r250PairedTape True)
  (r251NativeStitchExact True) (r251NativeRosterUnique True) (r251NativeCoverage True)
