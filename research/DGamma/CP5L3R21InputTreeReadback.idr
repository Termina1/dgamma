module DGamma.CP5L3R21InputTreeReadback

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R11WordLiveEnvironment
import DGamma.CP5L3R21CurrentFromRosters
import DGamma.CP5L3R21CurrentRows
import DGamma.CP5L3R21ExternalCorrespondence
import DGamma.CP5L3R21FixedMaps
import DGamma.CP5L3R21LiveRootsFixed
import DGamma.CP5L3R21RegistrationTree
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R21SameInputs
import DGamma.CP5L3R21TreeReadback
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Read the already checked native tree output at the *same actual tree*
||| inside the assembled old CP3 same-inputs witness.
public export
0 l3r21InputTreeReadback :
  ( leftFinalGenerations (generatedRegistrationTree (DPair.fst l3r21SameInputs)) =
      l3r11WordLiveEnvironment (the (DecEq Nat) %search) 0 [] (l3r21RetainedWord False),
    rightFinalGenerations (generatedRegistrationTree (DPair.fst l3r21SameInputs)) =
      l3r11WordLiveEnvironment (the (DecEq Nat) %search) 0 [] (l3r21RetainedWord True),
    leftDeletedGenerations (generatedRegistrationTree (DPair.fst l3r21SameInputs)) = [],
    rightDeletedGenerations (generatedRegistrationTree (DPair.fst l3r21SameInputs)) = [] )
l3r21InputTreeReadback = l3r21TreeReadback
