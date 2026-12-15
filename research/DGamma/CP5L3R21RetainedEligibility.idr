module DGamma.CP5L3R21RetainedEligibility

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R17AlignedBirth
import DGamma.CP5L3R17Birth
import DGamma.CP5L3R17ExternalBirth
import DGamma.CP5L3R18BirthCandidate
import DGamma.CP5L3R20ActivationPair
import DGamma.CP5L3R20AlignedActivationPath
import DGamma.CP5L3R20BirthEligibility
import DGamma.CP5L3R20NativeOpening
import DGamma.CP5L3R21AlignedResidentBirths
import DGamma.CP5L3R21FirstOpeningPlan
import DGamma.CP5L3R21NativeBirth
import DGamma.CP5L3R21RealizeFirstOpening
import DGamma.CP5L3R21ResidentCandidate
import DGamma.CP5L3R21RetainedCursor
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R21RootZeroAnchor
import Data.List
import Data.List.Elem
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Pair the two genuine first openings only inside their eligibility
||| consumer, then establish the actual candidate ancestry edge at that pair.
||| The foreign Begin on the right observes live 4@1; its episode is not
||| confused with Root0@0. No fixed map or final fiber is consulted.
public export
0 l3r21RetainedEligibility :
  (paired : L3R20ActivationPair l3r14CrossedProtocol (l3r21RetainedCursor False) (l3r21RetainedCursor True) **
    L3R20BirthEligibility [paired] (l3r21ResidentCandidate False) (l3r21ResidentCandidate True))
l3r21RetainedEligibility = certify
  (l3r21RealizeFirstOpening {owner = 0} {birth = 0} {opening = 2} (l3r21RetainedCursor False)
    (L3R21PastInsert (L3R21PastInsert (L3R21StopAtBegin Refl))))
  (l3r21RealizeFirstOpening {owner = 0} {birth = 0} {opening = 4} (l3r21RetainedCursor True)
    (L3R21PastInsert (L3R21PastInsert (L3R21PastForeignBegin (MkRegistrationGeneration 4 1) Refl notFour
      (L3R21PastAdvance (L3R21StopAtBegin Refl))))))
  where
    0 notFour : Not (the Nat 0 = 4)
    notFour Refl impossible

    0 makePair : L3R20NativeOpening (l3r21RetainedCursor False) 0 0 2 0 ->
      L3R20NativeOpening (l3r21RetainedCursor True) 0 0 4 0 ->
      L3R20ActivationPair l3r14CrossedProtocol (l3r21RetainedCursor False) (l3r21RetainedCursor True)
    makePair left right = MkL3R20ActivationPair 0 0 2 0 0 4 0
      (l3r7FixtureComponent 1) (l3r7FixtureComponent 1)
      (L3R17BornExternal (l3r21RootZeroAnchor False)) (L3R17BornExternal (l3r21RootZeroAnchor True)) left right
      (L3R17AlignExternal (l3r21RootZeroAnchor False) (l3r21RootZeroAnchor True))

    0 certify : L3R20NativeOpening (l3r21RetainedCursor False) 0 0 2 0 ->
      L3R20NativeOpening (l3r21RetainedCursor True) 0 0 4 0 ->
      (paired : L3R20ActivationPair l3r14CrossedProtocol (l3r21RetainedCursor False) (l3r21RetainedCursor True) **
        L3R20BirthEligibility [paired] (l3r21ResidentCandidate False) (l3r21ResidentCandidate True))
    certify left right = (makePair left right ** MkL3R20BirthEligibility {query = l3r21ResidentCandidate False}
      {selected = l3r21ResidentCandidate True} Refl Refl
      (L3R20AtActivation 0 2 (makePair left right) Here L3R20AtRoots) l3r21AlignedResidentBirths)
