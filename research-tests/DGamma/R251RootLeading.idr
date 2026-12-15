module DGamma.R251RootLeading

import DGamma.Calculus
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R250NativeEdges
import Data.Fin

%default total
%unbound_implicits off

||| The three actual leading root registrations, ending at native cut 3.
public export
0 r251RootLeading : Transitions (r250Cut 0) (r250Cut 3)
r251RootLeading = MoreTransitions (r250NativeEdge 0)
  (MoreTransitions (r250NativeEdge 1) (MoreTransitions (r250NativeEdge 2) NoTransitions))
