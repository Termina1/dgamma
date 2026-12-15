module DGamma.R255SecondReturnLabelSearch

import DGamma.Calculus
import DGamma.CP3
import DGamma.Coeffects
import DGamma.Core
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R253WordChoices
import DGamma.R253WordRuns
import DGamma.R254FirstReturnLabelWord
import DGamma.R254LifeBy
import DGamma.R255SecondReturnLabelWord
import Data.List
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| Only a label computation: both four-crossing paths reach the same word.
public export
0 r255SecondReturnLabelSearch : r253WordRuns (r254LifeBy r45NameEq 1) (r254LifeBy r45NameEq 4) 4
  r254FirstReturnLabelWord = [r255SecondReturnLabelWord, r255SecondReturnLabelWord]
r255SecondReturnLabelSearch = Refl
