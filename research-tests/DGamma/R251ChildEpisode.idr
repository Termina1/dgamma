module DGamma.R251ChildEpisode

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R251SerialEpisode
import DGamma.R251FinishEpisode
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Child3's checked lifecycle from its reached pre-Begin state (6) to 8.
public export
0 r251ChildEpisode : R251SerialEpisode Nat R45Key Unit String R45Value r45NameEq r45KeyEq 3 (r250Cut 6)
r251ChildEpisode = r251FinishEpisode r45NameEq r45KeyEq 3 (r250Cut 6) (r250Cut 7) (r250Cut 8)
  (MkBeginStep Refl) Refl Refl Refl
