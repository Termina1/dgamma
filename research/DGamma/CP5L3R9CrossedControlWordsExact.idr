module DGamma.CP5L3R9CrossedControlWordsExact

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R9CrossedControlWord
import DGamma.Core
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Entire observed words, including the absence of earlier/later generated
||| controls. The external root retirement at 16 is not in this domain.
export
0 l3r9CrossedControlWordsExact :
  ( l3r9CrossedControlWord False =
      [(11, False, MkRegistrationGeneration 3 8), (12, False, MkRegistrationGeneration 1 2),
       (13, False, MkRegistrationGeneration 2 4)],
    l3r9CrossedControlWord True =
      [(11, False, MkRegistrationGeneration 3 8), (12, False, MkRegistrationGeneration 2 4),
       (13, False, MkRegistrationGeneration 1 2)])
l3r9CrossedControlWordsExact = (Refl, Refl)
