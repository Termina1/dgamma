module DGamma.CP5L3R37ForkBirthsAdmitted

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R18FixedBirthEvidence
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R33ActualFork
import DGamma.CP5L3R33RetiredFork
import DGamma.CP5L3R33SameInputs
import DGamma.CP5L3R35ForkAdmission
import DGamma.CP5L3R37BilateralBirths
import DGamma.CP5L3R37BirthsFromR18
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| On the R35 full-admission fork even exact original payload matching
||| passes. The exclusion of the combined input is specifically control-side.
public export
0 l3r37ForkBirthsAdmitted : L3R37BilateralBirths (DPair.fst l3r33SameInputs)
l3r37ForkBirthsAdmitted = l3r37BirthsFromR18 l3r35ForkAdmission
