module DGamma.CP5L3R21LiveRootsFixed

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R21FixedMaps
import DGamma.CP5L3R21MovedRows
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Only 1 and 2 move under the fixed raw swap. On each actual registry
||| these names are either generated or absent, so all live roots are fixed.
public export
0 l3r21LiveRootsFixed :
  ( ((name : Nat) -> (fiber : Fiber Nat Void (const Unit) Unit Void) ->
       lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
         @{the (DecEq Nat) %search} name (registry (DPair.fst (l3r21RetainedReach False))) = Just fiber ->
       fiberParent fiber = Root -> renameForward (fst l3r21FixedMaps) name = name),
    ((name : Nat) -> (fiber : Fiber Nat Void (const Unit) Unit Void) ->
       lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
         @{the (DecEq Nat) %search} name (registry (DPair.fst (l3r21RetainedReach True))) = Just fiber ->
       fiberParent fiber = Root -> renameBackward (fst l3r21FixedMaps) name = name) )
l3r21LiveRootsFixed = (fixLeft, fixRight)
  where
    Cell : Type
    Cell = Fiber Nat Void (const Unit) Unit Void

    read : Bool -> Nat -> Maybe Cell
    read side selected = lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
      @{the (DecEq Nat) %search} selected (registry (DPair.fst (l3r21RetainedReach side)))

    0 childNotRoot : Just (the (Parent Nat) (ChildOf 0)) = Just Root -> Void
    childNotRoot Refl impossible

    0 contradiction : (side : Bool) -> (fiber : Cell) ->
      read side (if side then 2 else 1) = Just fiber -> fiberParent fiber = Root -> Void
    contradiction side fiber found root = childNotRoot (trans (sym (snd (l3r21MovedRows side)))
      (trans (cong (map (fiberParent {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void})) found)
        (cong Just root)))

    0 fixLeft : (name : Nat) -> (fiber : Cell) -> read False name = Just fiber ->
      fiberParent fiber = Root -> renameForward (fst l3r21FixedMaps) name = name
    fixLeft 0 _ _ _ = Refl
    fixLeft 1 fiber found root = void (contradiction False fiber found root)
    fixLeft 2 _ found _ = void (nothingIsNotJust (trans (sym (fst (l3r21MovedRows False))) found))
    fixLeft (S (S (S rest))) _ _ _ = Refl

    0 fixRight : (name : Nat) -> (fiber : Cell) -> read True name = Just fiber ->
      fiberParent fiber = Root -> renameBackward (fst l3r21FixedMaps) name = name
    fixRight 0 _ _ _ = Refl
    fixRight 1 _ found _ = void (nothingIsNotJust (trans (sym (fst (l3r21MovedRows True))) found))
    fixRight 2 fiber found root = void (contradiction True fiber found root)
    fixRight (S (S (S rest))) _ _ _ = Refl
