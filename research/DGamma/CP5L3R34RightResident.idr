module DGamma.CP5L3R34RightResident

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15PopCursor
import DGamma.CP5L3R17CursorPrefix
import DGamma.CP5L3R17GeneratedBirth
import DGamma.CP5L3R17LiveTail
import DGamma.CP5L3R18ResidentBirth
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R33ActualFork
import DGamma.CP5L3R33RetiredFork
import DGamma.CP5L3R34RightBirthCut
import DGamma.CP5L3R34RightCursor
import DGamma.CP5L3R34RightNativeBirth
import DGamma.CP5L3R34RightStampedTail
import DGamma.CP5L3R34RightUnbroken
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Native right birth and uninterrupted stamped residence are indexed by
||| the very same suffix, including the actual checked ORetire target.
public export
0 l3r34RightResident : (packet : L3R18ResidentBirth l3r14CrossedProtocol l3r34RightCursor
  [(0, MkRegistrationGeneration 0 0), (4, MkRegistrationGeneration 4 1), (2, MkRegistrationGeneration 2 5)]
  2 5 0 0 0 2 (l3r7FixtureComponent 3) ** nativeBirth packet = l3r34RightNativeBirth)
l3r34RightResident = (MkL3R18ResidentBirth l3r34RightNativeBirth 9 l3r34RightStampedTail
  Refl l3r34RightUnbroken ** Refl)
