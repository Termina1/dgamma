module DGamma.R255SecondReturnLabelWord

import DGamma.Calculus
import DGamma.R45BareDiamondDisciplineCounterexamplePositive

%default total
%unbound_implicits off

||| Expected observation word for the second return; not a separate tape.
public export
r255SecondReturnLabelWord : List (Action Nat R45Key R45Value Unit String)
r255SecondReturnLabelWord =
  [OInsert 0 Root r45Parent, OInsert 1 Root r45Child, OInsert 2 Root r45Child,
   LBegin 0, OInsert 3 (ChildOf 0) r45Child, LAdvance 0, LBegin 3, LAdvance 3,
   OInsert 4 Root r45Child, LBegin 2, LAdvance 2, LBegin 4, LAdvance 4, LBegin 1, LAdvance 1]
