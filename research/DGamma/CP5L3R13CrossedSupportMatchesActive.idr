module DGamma.CP5L3R13CrossedSupportMatchesActive

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R9CrossedEmptySupport
import DGamma.CP5L3R13CrossedOriginalInactive
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The exact replay-bundle field on the actual original endpoint, checked
||| by two observations rather than by a discipline/rank/independence oracle.
public export
0 l3r13CrossedSupportMatchesActive : (side : Bool) ->
  SupportMatchesActive {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
    (the (DecEq Nat) %search) (the (DecEq Void) %search) (DPair.fst (l3r7FixtureReach side))
l3r13CrossedSupportMatchesActive side actor =
  trans (cong (listMember @{the (DecEq Nat) %search} actor) (l3r9CrossedEmptySupport side))
    (sym (l3r13CrossedOriginalInactive side actor))
