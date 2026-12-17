module DGamma.CP5L3R22R21ScanReadback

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
import DGamma.CP5L3R22PairedNativeScan
import DGamma.CP5L3R22ProjectPairedScan
import DGamma.CP5L3R22R21EventDescriptor
import DGamma.CP5L3R22R21PairedScan

%default total
%unbound_implicits off

||| Read back both entire event words from the actual acceptance, not one
||| predicted hit or the endpoint roster. They are singleton on this pair.
public export
0 l3r22R21ScanReadback :
  ( leftEvents l3r22R21PairedScan = [l3r22R21EventDescriptor False],
    rightEvents l3r22R21PairedScan = [l3r22R21EventDescriptor True] )
l3r22R21ScanReadback = (Refl, Refl)
