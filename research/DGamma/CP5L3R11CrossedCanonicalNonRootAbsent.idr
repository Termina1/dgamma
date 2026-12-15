module DGamma.CP5L3R11CrossedCanonicalNonRootAbsent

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
import DGamma.CP5L3R9CrossedNoSupportedBirth
import DGamma.CP5L3R11CanonicalPresentOrigin
import DGamma.CP5L3R11CrossedOriginalRootOnly
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Any accepted canonical result of the indicated original has no current
||| name other than 0. This constrains the actual projected schedule field
||| without claiming equality to an earlier proposed two-edge tape.
public export
0 l3r11CrossedCanonicalNonRootAbsent : (side : Bool) ->
  (protocol : RegistrationProtocol Void (const Unit) Unit Void) ->
  (capital : IndependentCanonicalSchedule Nat Void Unit Void (const Unit) protocol
    (the (DecEq Nat) %search) (the (DecEq Void) %search) (DPair.fst (DPair.snd (l3r7FixtureReach side)))) ->
  (actor : Nat) -> (0 foreign : actor = 0 -> Void) ->
  lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
    @{the (DecEq Nat) %search} actor (registry (canonicalFinal (canonicalSchedule capital))) = Nothing
l3r11CrossedCanonicalNonRootAbsent side protocol capital actor foreign = observe
  (lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
    @{the (DecEq Nat) %search} actor (registry (canonicalFinal (canonicalSchedule capital)))) Refl
  where
    0 observe : (row : Maybe (Fiber Nat Void (const Unit) Unit Void)) ->
      (0 found : lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
        @{the (DecEq Nat) %search} actor (registry (canonicalFinal (canonicalSchedule capital))) = row) ->
      row = Nothing
    observe Nothing _ = Refl
    observe (Just fiber) found = case l3r11CanonicalPresentOrigin (the (DecEq Nat) %search)
      (the (DecEq Void) %search) protocol capital actor fiber found of
      Left (_ ** root) => void (foreign (fst (l3r11CrossedOriginalRootOnly side root)))
      Right (parent ** (_ ** (_, supported))) => void (l3r9CrossedNoSupportedBirth side parent supported)
