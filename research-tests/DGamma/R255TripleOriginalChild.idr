module DGamma.R255TripleOriginalChild

import DGamma.Calculus
import DGamma.CP3
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R252TripleCut
import DGamma.R252TripleTape
import DGamma.R254OriginalActionWord
import DGamma.R255GeneratedAtRead
import DGamma.R255RawReadFromWord
import Data.List

%default total
%unbound_implicits off

||| The original R252 tape itself has Child3 by parent 0 at ordinal 4.
public export
0 r255TripleOriginalChild :
  (birth : LocatedGeneratedRegistration 3 0 r45Child r252TripleTape ** registrationOrdinal birth = 4)
r255TripleOriginalChild = r255GeneratedAtRead r252TripleTape 4 3 0 r45Child
  (trans (r255RawReadFromWord r252TripleTape 4) (cong (\word => head' (drop 4 word)) r254OriginalActionWord))
