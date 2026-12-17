module DGamma.R249R189NoOriginalChildBirth

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5RawClosingRankSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R228R182State
import DGamma.R249R189NoSourceInsert

%default total
%unbound_implicits off

||| Generated birth accounting is empty for a physical reason, not because
||| the replay accepts an empty list of withdrawn generations.
public export
0 r249R189NoOriginalChildBirth :
  {child, parent : Nat} -> {component : Component R45Key R45Value Unit String} ->
  LocatedGeneratedRegistration child parent component (restoredIndependentTrace False) -> Void
r249R189NoOriginalChildBirth {child} {parent} {component} birth =
  snd r249R189NoSourceInsert (locatedActionOrdinal (generatedRegistrationActionOccurrence birth)) child parent component
    (rawClosingActionAtLocated Nat R45Key Unit String R45Value (restoredIndependentTrace False)
      (OInsert child (ChildOf parent) component) (generatedRegistrationActionOccurrence birth))
