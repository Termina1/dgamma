module DGamma.CP5L3R20CertifiedSiblingBatch

import DGamma.CP3
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R14VoidKeyProtocol
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15FixtureCursor
import DGamma.CP5L3R18AnchorFailure
import DGamma.CP5L3R18BirthCandidate
import DGamma.CP5L3R18PoolMatch
import DGamma.CP5L3R20ActivationPair
import DGamma.CP5L3R20BirthEligibility
import DGamma.CP5L3R20FixtureActivationPairs
import DGamma.CP5L3R20FixtureCandidate
import DGamma.CP5L3R20FixtureCertifiedHit
import DGamma.CP5L3R20FixtureEligibility
import DGamma.CP5L3R20FixturePool
import DGamma.CP5L3R20FixtureSelect
import DGamma.CP5L3R20FixtureSelectExact
import DGamma.CP5L3R20SelectFromPairs
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.Calculus
import DGamma.Coeffects
import Data.Fin
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| Only the two designated changed rows are requested for the patch.
||| Both right raw coordinates are read from the certified selector hits.
public export
0 l3r20CertifiedSiblingBatch : List (Nat, Nat)
l3r20CertifiedSiblingBatch = map claim [FZ, FS FZ]
  where
    0 claim : Fin 3 -> (Nat, Nat)
    claim role = (actor (l3r20FixtureCandidate False role), actor (DPair.fst (l3r20FixtureCertifiedHit False True role)))
