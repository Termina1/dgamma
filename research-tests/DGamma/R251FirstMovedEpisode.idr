module DGamma.R251FirstMovedEpisode

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R250RightFirstCuts
import DGamma.R251SerialEpisode
import DGamma.R251FinishEpisode
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| First post-prefix episode in each independently evaluated native tape.
public export
0 r251FirstMovedEpisode : (side : Bool) ->
  R251SerialEpisode Nat R45Key Unit String R45Value r45NameEq r45KeyEq (if side then 2 else 1) (r250Cut 8)
r251FirstMovedEpisode False = r251FinishEpisode r45NameEq r45KeyEq 1 (r250Cut 8) (r250Cut 9) (r250Cut 10)
  (MkBeginStep Refl) Refl Refl Refl
r251FirstMovedEpisode True = r251FinishEpisode r45NameEq r45KeyEq 2 (r250Cut 8) (r250RightFirstCut 1) (r250RightFirstCut 2)
  (MkBeginStep Refl) Refl Refl Refl
