module DGamma.CP5L3R11CrossedOriginalPresent

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.Core
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The original root and all three original generated names really are
||| present in both endpoint registries, even where support is empty.
public export
0 l3r11CrossedOriginalPresent : (side : Bool) -> (actor : Nat) -> Elem actor [0, 3, 1, 2] ->
  isJust (lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
    @{the (DecEq Nat) %search} actor (registry (DPair.fst (l3r7FixtureReach side)))) = True
l3r11CrossedOriginalPresent False Z _ = Refl
l3r11CrossedOriginalPresent False (S Z) _ = Refl
l3r11CrossedOriginalPresent False (S (S Z)) _ = Refl
l3r11CrossedOriginalPresent False (S (S (S Z))) _ = Refl
l3r11CrossedOriginalPresent True Z _ = Refl
l3r11CrossedOriginalPresent True (S Z) _ = Refl
l3r11CrossedOriginalPresent True (S (S Z)) _ = Refl
l3r11CrossedOriginalPresent True (S (S (S Z))) _ = Refl
l3r11CrossedOriginalPresent _ (S (S (S (S _)))) member = void (outside member)
  where
    0 outside : {n : Nat} -> Elem (S (S (S (S n)))) [0, 3, 1, 2] -> Void
    outside Here impossible
    outside (There Here) impossible
    outside (There (There Here)) impossible
    outside (There (There (There Here))) impossible
    outside (There (There (There (There none)))) = absurd none
