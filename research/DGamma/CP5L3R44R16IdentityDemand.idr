module DGamma.CP5L3R44R16IdentityDemand

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7CheckedWordCapital
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R16CrossedIdentityInputs
import DGamma.CP5L3R16CrossedOrdinaryIdentity
import DGamma.CP5L3R37CrossedIdentitySeparation
import DGamma.CP5L3R37ProposedInput
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.CP5L3R44AtExactBirths
import DGamma.CP5L3R44AtOrdinaryEndpoint
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Admit both query directions on the literal R16 identity input. Use
||| R37's original R18 birth packets and the genuine ordinary endpoint
||| at the observed raw map. No A9 proof or ConfluenceResult is passed.
public export
0 l3r44R16IdentityDemand : L3R43PortableStaticDemand (DPair.fst (l3r16CrossedIdentityInputs False True))
l3r44R16IdentityDemand = l3r44AtExactBirths (DPair.fst (l3r16CrossedIdentityInputs False True))
  (exactBirths (fst l3r37CrossedIdentitySeparation))
  (\bornL, bornR, liveL, liveR, image, fixed => l3r44AtOrdinaryEndpoint (DPair.fst (l3r16CrossedIdentityInputs False True))
    (fst (l3r7CheckedWordCapital (DPair.snd (DPair.snd (l3r7FixtureReach False)))))
    (fst (l3r7CheckedWordCapital (DPair.snd (DPair.snd (l3r7FixtureReach True)))))
    (replace {p = \raw => SystemEquivalentByRenaming Nat Void Unit Void (const Unit)
      (the (DecEq Nat) %search) (the (DecEq Void) %search) raw
      (DPair.fst (l3r7FixtureReach False)) (DPair.fst (l3r7FixtureReach True))}
      (sym (snd (DPair.snd (l3r16CrossedIdentityInputs False True))))
      (l3r16CrossedOrdinaryIdentity False True)) bornL bornR liveL liveR image fixed)
