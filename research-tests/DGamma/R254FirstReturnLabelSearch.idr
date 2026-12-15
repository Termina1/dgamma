module DGamma.R254FirstReturnLabelSearch

import DGamma.Calculus
import DGamma.CP3
import DGamma.Coeffects
import DGamma.Core
import DGamma.CP5ConfluenceRankObservationSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R252TripleCut
import DGamma.R252TripleTape
import DGamma.R253WordChoices
import DGamma.R253WordRuns
import DGamma.R254FirstReturnLabelWord
import DGamma.R254LifeBy
import DGamma.R254OriginalActionWord
import Data.List
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| For four crossings, the two bounded search paths return the same word.
||| This finite search alone does not assert that a native move succeeds.
public export
0 r254FirstReturnLabelSearch : r253WordRuns (r254LifeBy r45NameEq 1) (r254LifeBy r45NameEq 2) 4
  (o19ActionWord r252TripleTape) = [r254FirstReturnLabelWord, r254FirstReturnLabelWord]
r254FirstReturnLabelSearch = rewrite r254OriginalActionWord in Refl
