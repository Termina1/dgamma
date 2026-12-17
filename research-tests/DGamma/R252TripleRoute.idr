module DGamma.R252TripleRoute

import DGamma.R252OrderRoute

%default total
%unbound_implicits off

||| The requested word changes are distinct (1/2, then 1/4) after the
||| supported prefix. This request is not itself a success certificate.
public export
r252TripleRoute : R252OrderRoute Nat [0,3,1,2,4] [0,3,2,4,1]
r252TripleRoute = R252OrderNext [0,3,2,1,4] (R252OrderNext [0,3,2,4,1] R252OrderDone)
