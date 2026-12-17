module DGamma.CP5L3R30CrossedBirthInputs

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R28CrossedCurrent
import DGamma.CP5L3R28CrossedRegistration
import DGamma.CP5L3R28CrossedSameInputs
import DGamma.CP5L3R28RightReach
import DGamma.CP5L3R28RosterLookups
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Read the fixed premise's two coordinates from the exact accepted input.
public export
0 l3r30CrossedBirthInputs :
  ( lookupCurrentGeneration @{the (DecEq Nat) %search} 1
      (leftFinalGenerations (generatedRegistrationTree l3r28CrossedSameInputs)) = Just (MkRegistrationGeneration 1 2),
    renameForward (currentNameBijection (endpointRenaming l3r28CrossedSameInputs)) 1 = 2 )
l3r30CrossedBirthInputs = (fst (l3r28RosterLookups 1), Refl)
