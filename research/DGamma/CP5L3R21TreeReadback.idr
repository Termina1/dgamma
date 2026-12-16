module DGamma.CP5L3R21TreeReadback

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R11WordLiveEnvironment
import DGamma.CP5L3R12CertifyFullNative
import DGamma.CP5L3R12CertifyNativeSegment
import DGamma.CP5L3R12CheckedHead
import DGamma.CP5L3R12DiscardPlan
import DGamma.CP5L3R12FoldLeftNative
import DGamma.CP5L3R12FoldRightNative
import DGamma.CP5L3R12NativeDiscardSegment
import DGamma.CP5L3R12RawDiscardIndex
import DGamma.CP5L3R12UnconsCheckedWord
import DGamma.CP5L3R21FixedMaps
import DGamma.CP5L3R21RegistrationEventMatch
import DGamma.CP5L3R21RegistrationPost
import DGamma.CP5L3R21RegistrationPrefix
import DGamma.CP5L3R21RegistrationTree
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R21SurvivingEvent
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Read the actual CP3 registration-tree output, independently of the
||| later candidate selection. Both sides retain their generated stamps;
||| neither side recorded a discarded generation.
public export
0 l3r21TreeReadback :
  ( leftFinalGenerations l3r21RegistrationTree =
      l3r11WordLiveEnvironment (the (DecEq Nat) %search) 0 [] (l3r21RetainedWord False),
    rightFinalGenerations l3r21RegistrationTree =
      l3r11WordLiveEnvironment (the (DecEq Nat) %search) 0 [] (l3r21RetainedWord True),
    leftDeletedGenerations l3r21RegistrationTree = [],
    rightDeletedGenerations l3r21RegistrationTree = [] )
l3r21TreeReadback = (Refl, Refl, Refl, Refl)
