module DGamma.CP5L3R35ForkAdmission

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
import DGamma.CP5L3R17GeneratedBirth
import DGamma.CP5L3R18FixedBirthEvidence
import DGamma.CP5L3R18ResidentBirth
import DGamma.CP5L3R21NativeBirth
import DGamma.CP5L3R21RetainedCursor
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R33ActualFork
import DGamma.CP5L3R33RetiredFork
import DGamma.CP5L3R33RightChecked
import DGamma.CP5L3R33SameInputs
import DGamma.CP5L3R34AlignedBirths
import DGamma.CP5L3R34LeftResident
import DGamma.CP5L3R34RightCursor
import DGamma.CP5L3R34RightNativeBirth
import DGamma.CP5L3R34RightResident
import DGamma.CP5L3R35ForkCoordinates
import DGamma.CP5L3R35ForkRawImages
import DGamma.CP5L3R35GeneratedCoordinates
import DGamma.CP5L3R35OneGeneratedKey
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Apply the whole criterion at the original 10/9 CP3 input. Both R34
||| birth packets are passed intact; this does not separately specialize
||| a closed row match or either directional demand.
public export
0 l3r35ForkAdmission : L3R18FixedBirthEvidence l3r14CrossedProtocol (DPair.fst l3r33SameInputs)
l3r35ForkAdmission = l3r35OneGeneratedKey
  {nameEq = the (DecEq Nat) %search} {keyEq = the (DecEq Void) %search}
  {protocol = l3r14CrossedProtocol}
  {rowsL = [(0, MkRegistrationGeneration 0 0), (4, MkRegistrationGeneration 4 1), (2, MkRegistrationGeneration 2 5)]}
  {rowsR = [(0, MkRegistrationGeneration 0 0), (4, MkRegistrationGeneration 4 1), (2, MkRegistrationGeneration 2 5)]}
  {actorL = 2} {actorR = 2} {siteL = 5} {siteR = 5}
  {parentL = 0} {parentR = 0} {parentSiteL = 0} {parentSiteR = 0}
  {slotL = 0} {slotR = 0} {tagL = 2} {tagR = 2}
  {compL = l3r7FixtureComponent 3} {compR = l3r7FixtureComponent 3}
  (DPair.fst l3r33SameInputs) (l3r21RetainedCursor True) l3r34RightCursor Refl Refl
  (fst (snd (snd (DPair.snd l3r33SameInputs)))) (snd (snd (snd (DPair.snd l3r33SameInputs))))
  (fst l3r35ForkCoordinates) (snd l3r35ForkCoordinates)
  (fst l3r35ForkRawImages) (snd l3r35ForkRawImages)
  (l3r21NativeBirth True) l3r34RightNativeBirth l3r34LeftResident l3r34RightResident
  (fst l3r34AlignedBirths) (snd l3r34AlignedBirths)
