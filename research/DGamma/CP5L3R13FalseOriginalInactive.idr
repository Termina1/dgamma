module DGamma.CP5L3R13FalseOriginalInactive

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.Core
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Actual endpoint observation, independent of canonicalization or Lemma 70.
public export
0 l3r13FalseOriginalInactive : (actor : Nat) ->
  supportedActiveAt {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
    @{the (DecEq Nat) %search} actor (DPair.fst (l3r7FixtureReach False)) = False
l3r13FalseOriginalInactive 0 = Refl
l3r13FalseOriginalInactive 1 = Refl
l3r13FalseOriginalInactive 2 = Refl
l3r13FalseOriginalInactive 3 = Refl
l3r13FalseOriginalInactive (S (S (S (S other)))) = Refl
