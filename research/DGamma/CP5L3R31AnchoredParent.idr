module DGamma.CP5L3R31AnchoredParent

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R17ExternalBirth
import DGamma.CP5L3R21FixedMaps
import DGamma.CP5L3R21RetainedCursor
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R21RootZeroAnchor
import DGamma.CP5L3R22R21EventDescriptor
import DGamma.CP5L3R22R21ExactMatch
import DGamma.CP5L3R22SurvivingMatch
import DGamma.CP5L3R31ScannerAncestry
import Decidable.Equality

%default total
%unbound_implicits off

||| Link each matched parent stamp to the located Root0 at exact external
||| slot zero, on the same original, for either scanner query. Root4's
||| external birth is separate and is not in this generated ancestry.
public export
0 l3r31AnchoredParent : (fromRight : Bool) ->
  ( activationParentGeneration (leftMatchedActivation (retainedMatch (l3r22R21ExactMatch fromRight))) =
      MkRegistrationGeneration 0 (locatedActionOrdinal (rootOccurrence (l3r21RootZeroAnchor False))),
    activationParentGeneration (rightMatchedActivation (retainedMatch (l3r22R21ExactMatch fromRight))) =
      MkRegistrationGeneration 0 (locatedActionOrdinal (rootOccurrence (l3r21RootZeroAnchor True))) )
l3r31AnchoredParent fromRight =
  ( trans (cong activationParentGeneration (fst (l3r31ScannerAncestry fromRight)))
      (cong (MkRegistrationGeneration 0) (sym (rootSite (l3r21RootZeroAnchor False)))),
    trans (cong activationParentGeneration (fst (snd (l3r31ScannerAncestry fromRight))))
      (cong (MkRegistrationGeneration 0) (sym (rootSite (l3r21RootZeroAnchor True)))) )
