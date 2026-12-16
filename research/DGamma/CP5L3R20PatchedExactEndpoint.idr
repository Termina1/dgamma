module DGamma.CP5L3R20PatchedExactEndpoint

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R12CrossedSameInputs
import DGamma.CP5L3R16CrossedEndpointIdentity
import DGamma.CP5L3R19SiblingPatchedIdentity
import DGamma.CP5L3R19SiblingPatchedMap
import DGamma.CP5L3R20RenameExactEndpoint
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Exact endpoint at the finite permutation's output record on the actual
||| crossed history, rather than at the earlier hand-picked identity map.
public export
0 l3r20PatchedExactEndpoint :
  SystemEquivalentByRenamingModuloVestigial Nat Void Unit Void (const Unit)
    (the (DecEq Nat) %search) (the (DecEq Void) %search)
    (generatedRegistrationTree (DPair.fst (l3r12CrossedSameInputs False True)))
    l3r19SiblingPatchedMap
l3r20PatchedExactEndpoint = l3r20RenameExactEndpoint
  {old = identityNameBijection} {new = l3r19SiblingPatchedMap}
  (\actor => sym (fst (l3r19SiblingPatchedIdentity actor)))
  (\actor => sym (snd (l3r19SiblingPatchedIdentity actor)))
  (l3r16CrossedEndpointIdentity False True
    (generatedRegistrationTree (DPair.fst (l3r12CrossedSameInputs False True))))
