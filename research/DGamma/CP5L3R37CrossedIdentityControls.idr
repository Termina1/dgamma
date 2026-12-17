module DGamma.CP5L3R37CrossedIdentityControls

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R13ControlRoster
import DGamma.CP5L3R13CrossedRosterExact
import DGamma.CP5L3R16CrossedIdentityInputs
import DGamma.CP5L3R37BilateralControls
import DGamma.CP5L3R37ControlsAtSwappedRosters
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Nonempty reduced control capital at the genuine R16 identity input:
||| move occurrences at 12 and 13, with kind and birth stamp unchanged.
public export
0 l3r37CrossedIdentityControls : L3R37BilateralControls (the (DecEq Nat) %search)
  (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd (l3r7FixtureReach True)))
  (generatedGenerationBijection (DPair.fst (l3r16CrossedIdentityInputs False True)))
l3r37CrossedIdentityControls = replace {p = L3R37BilateralControls (the (DecEq Nat) %search)
  (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd (l3r7FixtureReach True)))}
  (sym (fst (DPair.snd (l3r16CrossedIdentityInputs False True))))
  (l3r37ControlsAtSwappedRosters (l3r13CrossedRosterExact False) (l3r13CrossedRosterExact True))
