module DGamma.CP5L3R11CrossedMapFixesLiveRoots

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R11CrossedOneTwoParents
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Root fixation holds for the proposed map in both directions. Its only
||| moved selectors are 1 and 2, which the actual original lookups show to
||| have parent 0 and therefore not to be roots.
public export
0 l3r11CrossedMapFixesLiveRoots : (side : Bool) -> (actor : Nat) ->
  (fiber : Fiber Nat Void (const Unit) Unit Void) ->
  (0 found : lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
    @{the (DecEq Nat) %search} actor (registry (DPair.fst (l3r7FixtureReach side))) = Just fiber) ->
  fiberParent fiber = Root ->
  (renameForward (fst l3r7SiblingRenamings) actor = actor,
   renameBackward (fst l3r7SiblingRenamings) actor = actor)
l3r11CrossedMapFixesLiveRoots _ Z _ _ _ = (Refl, Refl)
l3r11CrossedMapFixesLiveRoots side (S Z) fiber found rooted =
  void (childNotRoot (trans (sym (fst (l3r11CrossedOneTwoParents side)))
    (trans (cong (map fiberParent) found) (cong Just rooted))))
  where
    0 childNotRoot : Just (ChildOf (the Nat 0)) = Just Root -> Void
    childNotRoot Refl impossible
l3r11CrossedMapFixesLiveRoots side (S (S Z)) fiber found rooted =
  void (childNotRoot (trans (sym (snd (l3r11CrossedOneTwoParents side)))
    (trans (cong (map fiberParent) found) (cong Just rooted))))
  where
    0 childNotRoot : Just (ChildOf (the Nat 0)) = Just Root -> Void
    childNotRoot Refl impossible
l3r11CrossedMapFixesLiveRoots _ (S (S (S _))) _ _ _ = (Refl, Refl)
