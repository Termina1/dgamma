module DGamma.CP5L3R28RightRootsFixed

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R7SiblingRenamings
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

||| The crossed inverse fixes the actual right root. Its moved positions
||| are either absent (1) or literally a child (2).
public export
0 l3r28RightRootsFixed : (actor : Nat) -> (cell : Fiber Nat Void (const Unit) Unit Void) ->
  lookupFiber @{the (DecEq Nat) %search} actor (registry (DPair.fst l3r28RightReach)) = Just cell ->
  fiberParent cell = Root -> renameBackward (fst l3r7SiblingRenamings) actor = actor
l3r28RightRootsFixed Z _ _ _ = Refl
l3r28RightRootsFixed (S Z) _ found _ =
  case trans (sym (l3r28RightInactiveReadback 1)) (cong l3r16InactiveControlView found) of Refl impossible
l3r28RightRootsFixed (S (S Z)) _ found rooted =
  case trans (cong (Builtin.fst . Builtin.snd) (justInjective (trans (sym (l3r28RightInactiveReadback 2))
    (cong l3r16InactiveControlView found)))) rooted of Refl impossible
l3r28RightRootsFixed (S (S (S _))) _ _ _ = Refl
