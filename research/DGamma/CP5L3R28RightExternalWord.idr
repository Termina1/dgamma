module DGamma.CP5L3R28RightExternalWord

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureWord
import Data.List
import DGamma.CP5L3R12CertifyExternalRoster
import DGamma.CP5L3R12ExternalInputWord
import DGamma.CP5L3R12ExternalRosterReadback
import DGamma.CP5L3R28RightExternalObservation
import DGamma.CP5L3R28RightReach
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Native right external word, each skipped edge classified at its own
||| source registry, including both extra removals.
public export
0 l3r28RightExternalWord : L3R12ExternalInputWord (the (DecEq Nat) %search) 0
  (DPair.fst (DPair.snd l3r28RightReach))
  [(0, OInsert 0 Root (l3r7FixtureComponent 0)), (16, ORetire 0)]
l3r28RightExternalWord = replace
  {p = L3R12ExternalInputWord (the (DecEq Nat) %search) 0 (DPair.fst (DPair.snd l3r28RightReach))}
  l3r28RightExternalObservation
  (l3r12CertifyExternalRoster (the (DecEq Nat) %search) 0 (DPair.fst (DPair.snd l3r28RightReach)))
