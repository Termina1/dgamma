module DGamma.R251NativeLegacySelection

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R248SelectLegacyAdjacent
import DGamma.R250NativeCuts
import DGamma.R250PairedTape
import DGamma.R251NativeBlocks
import Data.List

%default total
%unbound_implicits off

||| Run the restricted selector on the actual left geometry. The desired
||| right order is a word, not a supplied target trace or safety witness.
public export
0 r251NativeLegacySelection :
  (premises : ReplayInvariantBundle Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq (r250PairedTape False)) ->
  UniqueRawNameInsertions Nat R45Key Unit String R45Value r45NameEq r45KeyEq (r250PairedTape False) ->
  Maybe (swap : AdjacentActorOrderSwap Nat [0,3,1,2] [0,3,2,1] **
    safety : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
      (r250PairedTape False) (r251NativeBlocks False) premises **
    OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
      (r250PairedTape False) (r251NativeBlocks False) premises safety)
r251NativeLegacySelection premises unique = r248SelectLegacyAdjacent r45Protocol r45NameEq r45KeyEq
  [0,3,1,2] [0,3,2,1] (r250PairedTape False) (r251NativeBlocks False) premises unique
