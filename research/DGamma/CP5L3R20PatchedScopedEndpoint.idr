module DGamma.CP5L3R20PatchedScopedEndpoint

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R12CrossedSameInputs
import DGamma.CP5L3R18ChosenEndpoint
import DGamma.CP5L3R19ClosedClaims
import DGamma.CP5L3R19ComposeRight
import DGamma.CP5L3R19RightPermutation
import DGamma.CP5L3R19SiblingPatchChecked
import DGamma.CP5L3R19SiblingPatchedMap
import DGamma.CP5L3R19SiblingPatchedScope
import DGamma.CP5L3R20PatchedExactEndpoint
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

public export
0 l3r20PatchedScopedEndpoint :
  (result : L3R18ChosenEndpoint (the (DecEq Nat) %search) (the (DecEq Void) %search)
    (DPair.fst (l3r12CrossedSameInputs False True)) ** chosen result = l3r19SiblingPatchedMap)
l3r20PatchedScopedEndpoint = case l3r19SiblingPatchedScope of
  (forward, backward) =>
    (MkL3R18ChosenEndpoint {inputs = DPair.fst (l3r12CrossedSameInputs False True)}
      l3r19SiblingPatchedMap forward backward l3r20PatchedExactEndpoint ** Refl)
