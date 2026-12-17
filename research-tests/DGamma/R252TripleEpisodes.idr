module DGamma.R252TripleEpisodes

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Core
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R251FinishEpisode
import DGamma.R251SerialEpisode
import DGamma.R252TripleCut
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Native Begin/Finish pairs on the one source suffix, with installed
||| ownership from R251. No alternate execution supplies any window.
public export
0 r252TripleEpisodes :
  (R251SerialEpisode Nat R45Key Unit String R45Value r45NameEq r45KeyEq 1 (r252TripleCut 1),
   R251SerialEpisode Nat R45Key Unit String R45Value r45NameEq r45KeyEq 2 (r252TripleCut 3),
   R251SerialEpisode Nat R45Key Unit String R45Value r45NameEq r45KeyEq 4 (r252TripleCut 5))
r252TripleEpisodes =
  (r251FinishEpisode r45NameEq r45KeyEq 1 (r252TripleCut 1) (r252TripleCut 2) (r252TripleCut 3)
     (MkBeginStep Refl) Refl Refl Refl,
   r251FinishEpisode r45NameEq r45KeyEq 2 (r252TripleCut 3) (r252TripleCut 4) (r252TripleCut 5)
     (MkBeginStep Refl) Refl Refl Refl,
   r251FinishEpisode r45NameEq r45KeyEq 4 (r252TripleCut 5) (r252TripleCut 6) (r252TripleCut 7)
     (MkBeginStep Refl) Refl Refl Refl)
