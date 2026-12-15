module DGamma.R251LastMovedEpisode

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
import DGamma.R251FirstMovedEpisode
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The last root is licensed from the end of the actual first-root tile.
public export
0 r251LastMovedEpisode : (side : Bool) ->
  R251SerialEpisode Nat R45Key Unit String R45Value r45NameEq r45KeyEq (if side then 1 else 2)
    (episodeEndState (r251FirstMovedEpisode side))
r251LastMovedEpisode False = r251FinishEpisode r45NameEq r45KeyEq 2 (r250Cut 10) (r250Cut 11) (r250Cut 12)
  (MkBeginStep Refl) Refl Refl Refl
r251LastMovedEpisode True = r251FinishEpisode r45NameEq r45KeyEq 1 (r250RightFirstCut 2) (r250RightFirstCut 3) (r250Cut 12)
  (MkBeginStep Refl) Refl Refl Refl
