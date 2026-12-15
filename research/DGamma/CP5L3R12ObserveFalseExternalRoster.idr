module DGamma.CP5L3R12ObserveFalseExternalRoster

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R12ExternalHeadFlag
import DGamma.CP5L3R12ExternalRosterReadback
import DGamma.CP5L3R12RootControlFlag
import DGamma.Core
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Only proof-free observation of the unswapped original: its actual root
||| Insert and root Retire, including their physical coordinates.
public export
0 l3r12ObserveFalseExternalRoster :
  l3r12ExternalRosterReadback (the (DecEq Nat) %search) 0 (DPair.fst (DPair.snd (l3r7FixtureReach False))) =
  [(0, OInsert 0 Root (l3r7FixtureComponent 0)), (16, ORetire 0)]
l3r12ObserveFalseExternalRoster = Refl
