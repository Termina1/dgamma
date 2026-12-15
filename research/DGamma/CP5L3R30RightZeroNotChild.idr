module DGamma.CP5L3R30RightZeroNotChild

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R16InactiveControlView
import DGamma.CP5L3R28RightInactiveReadback
import DGamma.CP5L3R28RightReach
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The other live right key is a root, not a resident generated birth.
public export
0 l3r30RightZeroNotChild : (parent : Nat) -> (fiber : Fiber Nat Void (const Unit) Unit Void) ->
  lookupFiber @{the (DecEq Nat) %search} 0 (registry (DPair.fst l3r28RightReach)) = Just fiber ->
  fiberParent fiber = ChildOf parent -> Void
l3r30RightZeroNotChild parent fiber found child = reject
  (trans (cong (fst . snd) (justInjective (trans (sym (l3r28RightInactiveReadback 0))
    (cong l3r16InactiveControlView found)))) child)
  where
    0 reject : Root = ChildOf parent -> Void
    reject Refl impossible
