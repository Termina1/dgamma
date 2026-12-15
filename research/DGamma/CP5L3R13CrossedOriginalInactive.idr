module DGamma.CP5L3R13CrossedOriginalInactive

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R13FalseOriginalInactive
import DGamma.CP5L3R13TrueOriginalInactive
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

||| Exact absence of active actors on either original endpoint.
public export
0 l3r13CrossedOriginalInactive : (side : Bool) -> (actor : Nat) ->
  supportedActiveAt {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
    @{the (DecEq Nat) %search} actor (DPair.fst (l3r7FixtureReach side)) = False
l3r13CrossedOriginalInactive False actor = l3r13FalseOriginalInactive actor
l3r13CrossedOriginalInactive True actor = l3r13TrueOriginalInactive actor
