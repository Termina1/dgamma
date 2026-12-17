module DGamma.R254FirstReturnLabelWord

import DGamma.Calculus
import DGamma.R45BareDiamondDisciplineCounterexamplePositive

%default total
%unbound_implicits off

||| Pure observation word, not a second tape or a checked execution.
public export
r254FirstReturnLabelWord : List (Action Nat R45Key R45Value Unit String)
r254FirstReturnLabelWord =
  [OInsert 0 Root r45Parent, OInsert 1 Root r45Child, OInsert 2 Root r45Child,
   LBegin 0, OInsert 3 (ChildOf 0) r45Child, LAdvance 0, LBegin 3, LAdvance 3,
   OInsert 4 Root r45Child, LBegin 2, LAdvance 2, LBegin 1, LAdvance 1, LBegin 4, LAdvance 4]
