module DGamma.R250NativeBirthFacts

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R250PairedTape
import Data.List
import Data.Nat
import Decidable.Equality
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5RawClosingRankSpike
import DGamma.R250PairedBirthRead

%default total
%unbound_implicits off

||| Read any actual generated occurrence, not just the previously selected
||| witness. On either native tape it has the same physical stamp and row.
public export
0 r250NativeBirthFacts : (side : Bool) -> {child, parent : Nat} ->
  {component : Component R45Key R45Value Unit String} ->
  (birth : LocatedGeneratedRegistration child parent component (r250PairedTape side)) ->
  (registrationOrdinal birth = 4, child = 3, parent = 0, component = r45Child)
r250NativeBirthFacts side {child} {parent} {component} birth =
  r250PairedBirthRead side (registrationOrdinal birth) child (ChildOf parent) component
    (rawClosingActionAtLocated Nat R45Key Unit String R45Value (r250PairedTape side)
      (OInsert child (ChildOf parent) component) (generatedRegistrationActionOccurrence birth))
