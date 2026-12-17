module DGamma.CP5L3R23R21AcceptedLookups

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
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

||| Read the demanded generated stamps in CP3's own final indices for the
||| existing R21 acceptance, not in an independent demand enumeration.
public export
0 l3r23R21AcceptedLookups :
  ( lookupCurrentGeneration @{the (DecEq Nat) %search} 1 (leftFinalGenerations l3r21RegistrationTree) =
      Just (MkRegistrationGeneration 1 3),
    lookupCurrentGeneration @{the (DecEq Nat) %search} 2 (rightFinalGenerations l3r21RegistrationTree) =
      Just (MkRegistrationGeneration 2 5) )
l3r23R21AcceptedLookups = (Refl, Refl)
