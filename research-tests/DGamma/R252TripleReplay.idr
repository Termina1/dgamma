module DGamma.R252TripleReplay

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Core
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R250ReachedReplayBundle
import DGamma.R252TripleAligned
import DGamma.R252TripleCut
import DGamma.R252TripleDiscipline
import DGamma.R252TripleTape
import DGamma.R252TripleTerminal
import Data.List
import Data.List.Elem
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Honest replay capital from the newly reached full tape. Its reuse of
||| R250 is via the generic R45 producer, not the old four-row bundle.
public export
0 r252TripleReplay : ReplayInvariantBundle Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq r252TripleTape
r252TripleReplay = r250ReachedReplayBundle
  (MkReachedFromEmpty (r250Cut 0) r252TripleTape r252TripleAligned Refl Refl)
  r252TripleDiscipline (fst r252TripleTerminal) (fst (snd r252TripleTerminal)) (snd (snd r252TripleTerminal))
