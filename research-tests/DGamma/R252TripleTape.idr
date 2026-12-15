module DGamma.R252TripleTape

import DGamma.Calculus
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R251RootLeading
import DGamma.R252TripleAfterRoots
import DGamma.R252TripleCut

%default total
%unbound_implicits off

||| One original native tape; no opposite-word tape is constructed for B.
public export
0 r252TripleTape : Transitions (r250Cut 0) (r252TripleCut 7)
r252TripleTape = appendTransitions r251RootLeading r252TripleAfterRoots
