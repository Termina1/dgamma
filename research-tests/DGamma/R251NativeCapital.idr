module DGamma.R251NativeCapital

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R250PairedTape
import DGamma.R250PairedCapitalGivenBlocks
import DGamma.R251NativeBlocks

%default total
%unbound_implicits off

||| The R250 actual placement, reduction and accounting now have their
||| own checked native decomposition. Neither tape is a selector result.
public export
0 r251NativeCapital : (side : Bool) ->
  IndependentCanonicalSchedule Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq (r250PairedTape side)
r251NativeCapital side = r250PairedCapitalGivenBlocks side (r251NativeBlocks side)
