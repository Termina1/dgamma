module DGamma.CP5L3R28CrossedRosters

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R12CrossedNativeLeg
import DGamma.CP5L3R12NativeDiscardSegment
import DGamma.CP5L3R12RawDiscardIndex
import DGamma.CP5L3R12RegisterNativeLegs
import DGamma.CP5L3R28CrossedRegistration
import DGamma.CP5L3R28RightNativeLeg
import DGamma.CP5L3R28RightReach
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Native bilateral index readback. Removing a resident deletes the live
||| coordinate, not the historical evidence that the birth was discarded.
public export
0 l3r28CrossedRosters :
  ( leftFinalGenerations l3r28CrossedRegistration =
      [(0, MkRegistrationGeneration 0 0), (1, MkRegistrationGeneration 1 2),
       (2, MkRegistrationGeneration 2 4), (3, MkRegistrationGeneration 3 8)],
    rightFinalGenerations l3r28CrossedRegistration =
      [(0, MkRegistrationGeneration 0 0), (2, MkRegistrationGeneration 2 4)],
    leftDeletedGenerations l3r28CrossedRegistration =
      [MkRegistrationGeneration 3 8, MkRegistrationGeneration 2 4, MkRegistrationGeneration 1 2],
    rightDeletedGenerations l3r28CrossedRegistration =
      [MkRegistrationGeneration 3 8, MkRegistrationGeneration 2 4, MkRegistrationGeneration 1 2])
l3r28CrossedRosters = (Refl, Refl, Refl, Refl)
