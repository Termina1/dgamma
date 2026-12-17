module DGamma.CP5L3R11CrossedCanonicalRootControl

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
import DGamma.CP5L3R11CrossedCanonicalRawWithdrawals
import DGamma.CP5L3R11CrossedOriginalRootControl
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Root 0 is outside the actual withdrawal list of every supplied capital.
||| Its genuine canonical lookup has the original root control, independently
||| of what native trace or reduction was used to reach that endpoint.
public export
0 l3r11CrossedCanonicalRootControl : (side : Bool) ->
  (protocol : RegistrationProtocol Void (const Unit) Unit Void) ->
  (capital : IndependentCanonicalSchedule Nat Void Unit Void (const Unit) protocol
    (the (DecEq Nat) %search) (the (DecEq Void) %search) (DPair.fst (DPair.snd (l3r7FixtureReach side)))) ->
  FiberControlMaybeRelated
    (Just (MkFiber (l3r7FixtureComponent 0) Root True emptyOwned (Inactive Nothing)))
    (lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
      @{the (DecEq Nat) %search} 0 (registry (canonicalFinal (canonicalSchedule capital))))
l3r11CrossedCanonicalRootControl side protocol capital =
  fiberControlMaybeTransitive (fiberControlMaybeSymmetric (l3r11CrossedOriginalRootControl side))
    (endpointControlsOutside (canonicalEndpoint (canonicalSchedule capital)) 0
      (\withdrawn => noRoot (fst (l3r11CrossedCanonicalRawWithdrawals side protocol capital 0) withdrawn)))
  where
    0 noRoot : Elem (the Nat 0) [3, 1, 2] -> Void
    noRoot Here impossible
    noRoot (There Here) impossible
    noRoot (There (There Here)) impossible
    noRoot (There (There (There none))) = absurd none
