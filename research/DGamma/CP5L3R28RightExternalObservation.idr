module DGamma.CP5L3R28RightExternalObservation

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R12ExternalHeadFlag
import DGamma.CP5L3R12ExternalRosterReadback
import DGamma.CP5L3R12RootControlFlag
import DGamma.CP5L3R28RightReach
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

||| The added removals are both internal when observed at their own cuts.
public export
0 l3r28RightExternalObservation :
  l3r12ExternalRosterReadback (the (DecEq Nat) %search) 0 (DPair.fst (DPair.snd l3r28RightReach)) =
  [(0, OInsert 0 Root (l3r7FixtureComponent 0)), (16, ORetire 0)]
l3r28RightExternalObservation = Refl
