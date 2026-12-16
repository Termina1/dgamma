module DGamma.CP5L3R44ForkBirthControlSeparation

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R33ActualFork
import DGamma.CP5L3R33RetiredFork
import DGamma.CP5L3R33SameInputs
import DGamma.CP5L3R37BilateralBirths
import DGamma.CP5L3R37ForkBirthsAdmitted
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.CP5L3R44RejectIdentityFork
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| R33 and R35 are the same identity fork. Full exact births are admitted
||| on that input; the portable criterion still rejects its real Retire.
public export
0 l3r44ForkBirthControlSeparation :
  (L3R37BilateralBirths (DPair.fst l3r33SameInputs),
   Not (L3R43PortableStaticDemand (DPair.fst l3r33SameInputs)))
l3r44ForkBirthControlSeparation = (l3r37ForkBirthsAdmitted, l3r44RejectIdentityFork)
