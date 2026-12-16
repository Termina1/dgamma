module DGamma.L2R38Root4Frame

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R35LeafSuffix
import DGamma.L2R36LeafFinish
import DGamma.L2R36LeafLookups
import DGamma.L2R36SiblingCells
import DGamma.L2R37LeafValid
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Pointwise observations across one checked Root4 life. Untouched
||| includes lookup failure, not just Fibers that are still installed.
public export
record Root4Frame (0 before, after : SystemState Nat Bool (\key => Unit) Unit String) where
  constructor MkRoot4Frame
  0 cellsBeforeRoot4 : SiblingFinishedCells before
  0 root4Foreign : (n : Nat) -> (0 other : Not (n = 4)) ->
    lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
      @{fst fixtureDictionaries} n (registry after) = lookupFiber @{fst fixtureDictionaries} n (registry before)
  0 root4CheckedActive :
    lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
      @{fst fixtureDictionaries} 4 (registry after) =
        Just (setFiberLifecycle (freshFiber (anchorComponent True) Root) (Active id EmptyView))
  0 root4Monitor : registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} after = True

||| The written cell and monitor come from the terminal checked Finish;
||| the other observations are sourced by the actual two-step footprint.
export
0 observeRoot4Life : {0 before, after : SystemState Nat Bool (\key => Unit) Unit String} ->
  (0 beforeCells : SiblingFinishedCells before) ->
  (life : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [4] before after) ->
  Root4Frame before after
observeRoot4Life beforeCells life = MkRoot4Frame beforeCells
  (\n, other => leafLifeForeignLookup (fst fixtureDictionaries) (snd fixtureDictionaries) n (outside other) life)
  (singletonLeafFinishedLookup (fst fixtureDictionaries) (snd fixtureDictionaries) 4 Root
    (componentProvisions (anchorComponent True))
    (otherFinishedCell beforeCells 4 rootNotChild) life)
  (singletonLeafValid (fst fixtureDictionaries) (snd fixtureDictionaries) life)
  where
    0 rootNotChild : Not (the Nat 4 = 3)
    rootNotChild Refl impossible
    0 outside : {0 n : Nat} -> (0 other : Not (n = 4)) -> Elem n [4] -> Void
    outside other Here = other Refl
    outside other (There next) = absurd next

||| Child3 stays the actual active child of parent0, not just some
||| occupant with an equivalent lookup projection.
export
0 childAcrossRoot4 : {0 before, after : SystemState Nat Bool (\key => Unit) Unit String} ->
  (0 frame : Root4Frame before after) ->
  lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    @{fst fixtureDictionaries} 3 (registry after) =
      Just (setFiberLifecycle (freshFiber (siblingProgram []) (ChildOf 0)) (Active id EmptyView))
childAcrossRoot4 frame = trans (root4Foreign frame 3 apart) (finishedChildCell (cellsBeforeRoot4 frame))
  where
    0 apart : Not (the Nat 3 = 4)
    apart Refl impossible

||| Root5's physical fresh keyed cell persists on either actual side.
||| The post-opening check will read the second proof, not a model cut.
export
0 root5AcrossRoot4 : {0 before, after : SystemState Nat Bool (\key => Unit) Unit String} ->
  (0 frame : Root4Frame before after) ->
  (lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
     @{fst fixtureDictionaries} 5 (registry before) = Just (freshFiber (anchorComponent False) Root),
   lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
     @{fst fixtureDictionaries} 5 (registry after) = Just (freshFiber (anchorComponent False) Root))
root5AcrossRoot4 {before} frame = (readBefore, trans (root4Foreign frame 5 notFour) readBefore)
  where
    0 notThree : Not (the Nat 5 = 3)
    notThree Refl impossible
    0 notFour : Not (the Nat 5 = 4)
    notFour Refl impossible
    0 readBefore : lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
      @{fst fixtureDictionaries} 5 (registry before) = Just (freshFiber (anchorComponent False) Root)
    readBefore = otherFinishedCell (cellsBeforeRoot4 frame) 5 notThree

||| Both physically removed siblings remain absent pointwise. This is
||| not an assertion that their historical generations were withdrawn.
export
0 removedSiblingsAcrossRoot4 : {0 before, after : SystemState Nat Bool (\key => Unit) Unit String} ->
  (0 frame : Root4Frame before after) ->
  (lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
     @{fst fixtureDictionaries} 1 (registry before) = Nothing,
   lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
     @{fst fixtureDictionaries} 1 (registry after) = Nothing,
   lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
     @{fst fixtureDictionaries} 2 (registry before) = Nothing,
   lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
     @{fst fixtureDictionaries} 2 (registry after) = Nothing)
removedSiblingsAcrossRoot4 {before} frame =
  (beforeOne, trans (root4Foreign frame 1 oneNotFour) beforeOne,
   beforeTwo, trans (root4Foreign frame 2 twoNotFour) beforeTwo)
  where
    0 oneNotThree : Not (the Nat 1 = 3)
    oneNotThree Refl impossible
    0 oneNotFour : Not (the Nat 1 = 4)
    oneNotFour Refl impossible
    0 twoNotThree : Not (the Nat 2 = 3)
    twoNotThree Refl impossible
    0 twoNotFour : Not (the Nat 2 = 4)
    twoNotFour Refl impossible
    0 beforeOne : lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
      @{fst fixtureDictionaries} 1 (registry before) = Nothing
    beforeOne = otherFinishedCell (cellsBeforeRoot4 frame) 1 oneNotThree
    0 beforeTwo : lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
      @{fst fixtureDictionaries} 2 (registry before) = Nothing
    beforeTwo = otherFinishedCell (cellsBeforeRoot4 frame) 2 twoNotThree
