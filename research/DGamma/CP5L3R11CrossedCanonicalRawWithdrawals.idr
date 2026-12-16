module DGamma.CP5L3R11CrossedCanonicalRawWithdrawals

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R11CrossedCanonicalDiscardRoster
import DGamma.CP5L3R11CrossedCanonicalNonRootAbsent
import DGamma.CP5L3R11CrossedOriginalPresent
import DGamma.CP5L3R11DisappearedNameWithdrawn
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| On any accepted canonical schedule of an original, the raw withdrawals
||| are exactly 3, 1, and 2 as a membership set. In particular 1 must be
||| omitted canonically even though its ORIGINAL row is not vestigial.
public export
0 l3r11CrossedCanonicalRawWithdrawals : (side : Bool) ->
  (protocol : RegistrationProtocol Void (const Unit) Unit Void) ->
  (capital : IndependentCanonicalSchedule Nat Void Unit Void (const Unit) protocol
    (the (DecEq Nat) %search) (the (DecEq Void) %search) (DPair.fst (DPair.snd (l3r7FixtureReach side)))) ->
  (actor : Nat) ->
  ( Elem actor (endpointWithdrawnNames (canonicalEndpoint (canonicalSchedule capital))) -> Elem actor [3, 1, 2],
    Elem actor [3, 1, 2] -> Elem actor (endpointWithdrawnNames (canonicalEndpoint (canonicalSchedule capital))))
l3r11CrossedCanonicalRawWithdrawals side protocol capital actor =
  ( \withdrawn => case endpointNameHasWithdrawnGeneration (canonicalEndpoint (canonicalSchedule capital)) actor withdrawn of
      (site ** stamped) => elemMap generationName
        (fst (l3r11CrossedCanonicalDiscardRoster side protocol capital (MkRegistrationGeneration actor site)) stamped),
    \original => l3r11DisappearedNameWithdrawn (the (DecEq Nat) %search) (the (DecEq Void) %search)
      (canonicalEndpoint (canonicalSchedule capital)) actor (l3r11CrossedOriginalPresent side actor (There original))
      (l3r11CrossedCanonicalNonRootAbsent side protocol capital actor (\zero => missingRoot (replace {p = \selected => Elem selected [3, 1, 2]} zero original))))
  where
    0 missingRoot : Elem (the Nat 0) [3, 1, 2] -> Void
    missingRoot Here impossible
    missingRoot (There Here) impossible
    missingRoot (There (There Here)) impossible
    missingRoot (There (There (There none))) = absurd none
