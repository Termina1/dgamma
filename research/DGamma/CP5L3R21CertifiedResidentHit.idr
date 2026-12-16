module DGamma.CP5L3R21CertifiedResidentHit

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R17Birth
import DGamma.CP5L3R18AnchorFailure
import DGamma.CP5L3R18BirthCandidate
import DGamma.CP5L3R18NativeBirthPath
import DGamma.CP5L3R18PoolMatch
import DGamma.CP5L3R18ResolveAncestry
import DGamma.CP5L3R18SelectBirthInPool
import DGamma.CP5L3R20ActivationLedgers
import DGamma.CP5L3R20ActivationPair
import DGamma.CP5L3R20AlignedActivationPath
import DGamma.CP5L3R20BirthEligibility
import DGamma.CP5L3R20SelectFromPairs
import DGamma.CP5L3R21NativeBirth
import DGamma.CP5L3R21ResidentCandidate
import DGamma.CP5L3R21RetainedCursor
import DGamma.CP5L3R21RetainedEligibility
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R21RootZeroAnchor
import DGamma.CP5L3R21SelectResident
import Data.List
import Data.List.Elem
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| State the actual candidate returned by selection together with its
||| structural eligibility. The exact equality pins the hit, not just its tag.
public export
0 l3r21CertifiedResidentHit :
  (selected : L3R18BirthCandidate l3r14CrossedProtocol (l3r21RetainedCursor True) **
    ( l3r21SelectResident = Right (L3R18OnlyInPool selected),
      L3R20BirthEligibility [DPair.fst l3r21RetainedEligibility] (l3r21ResidentCandidate False) selected,
      actor selected = 2, birthSite selected = 5 ))
l3r21CertifiedResidentHit = (l3r21ResidentCandidate True ** (Refl, DPair.snd l3r21RetainedEligibility, Refl, Refl))
