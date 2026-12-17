module DGamma.CP5L3R9CrossedNoSupportedBirth

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R9CrossedEmptySupport
import DGamma.Core
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The supported-child premise of replayedGeneratedBirthMatched cannot
||| hold on either of the original diagnostic endpoints, for any raw name.
export
0 l3r9CrossedNoSupportedBirth : (order : Bool) -> (actor : Nat) ->
  isSupported {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
    @{the (DecEq Nat) %search} @{the (DecEq Void) %search} actor (DPair.fst (l3r7FixtureReach order)) = True -> Void
l3r9CrossedNoSupportedBirth order actor supported =
  impossibleSupport (trans (sym supported) (cong (listMember @{the (DecEq Nat) %search} actor)
    (l3r9CrossedEmptySupport order)))
  where
    0 impossibleSupport : True = False -> Void
    impossibleSupport Refl impossible
