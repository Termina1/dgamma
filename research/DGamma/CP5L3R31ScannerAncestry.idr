module DGamma.CP5L3R31ScannerAncestry

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R21FixedMaps
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R22CutScannerPosition
import DGamma.CP5L3R22R21EventDescriptor
import DGamma.CP5L3R22R21ExactMatch
import DGamma.CP5L3R22RetainedCut
import DGamma.CP5L3R22SurvivingMatch
import DGamma.Metatheory
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Both queries read parent generation 0@0 on each original, with the
||| distinct Begin coordinates 2 and 4 and actual scanner counters zero.
||| The counters are not evidence of pending program slots by themselves.
public export
0 l3r31ScannerAncestry : (fromRight : Bool) ->
  ( leftMatchedActivation (retainedMatch (l3r22R21ExactMatch fromRight)) =
      MkRegistrationActivation (MkRegistrationGeneration 0 0) 2,
    rightMatchedActivation (retainedMatch (l3r22R21ExactMatch fromRight)) =
      MkRegistrationActivation (MkRegistrationGeneration 0 0) 4,
    childrenBornInActivation @{the (DecEq Nat) %search}
      (survivingActivation (retainedAtCut (cutL (l3r22R21ExactMatch fromRight))))
      (indexedSurvivingChildCounts (birthIndex (cutL (l3r22R21ExactMatch fromRight)))) = 0,
    childrenBornInActivation @{the (DecEq Nat) %search}
      (survivingActivation (retainedAtCut (cutR (l3r22R21ExactMatch fromRight))))
      (indexedSurvivingChildCounts (birthIndex (cutR (l3r22R21ExactMatch fromRight)))) = 0 )
l3r31ScannerAncestry fromRight =
  ( justInjective (sym (leftActivationPresent (retainedMatch (l3r22R21ExactMatch fromRight)))),
    justInjective (sym (rightActivationPresent (retainedMatch (l3r22R21ExactMatch fromRight)))),
    sym (l3r22CutScannerPosition (cutL (l3r22R21ExactMatch fromRight))),
    sym (l3r22CutScannerPosition (cutR (l3r22R21ExactMatch fromRight))) )
