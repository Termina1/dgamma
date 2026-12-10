module DGamma.L2R38ExtendedSupport

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R27Program
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R35EdgeFactory
import DGamma.L2R35OriginalSupport
import DGamma.L2R36SupportAtCell
import DGamma.L2R38Root45Cells
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| All actually occupied cells have empty dependencies; the sole
||| ChildOf describes the actual retained Child3 at parent0.
export
0 root45CellShape : {0 end : SystemState Nat Bool (\key => Unit) Unit String} ->
  (0 cells : Root45Cells end) -> (n : Nat) -> (fiber : Fiber Nat Bool (\key => Unit) Unit String) ->
  (0 found : lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    @{fst fixtureDictionaries} n (registry end) = Just fiber) ->
  (dependencies (componentDependencies (fiberComponent fiber)) = [],
   (parent : Nat) -> fiberParent fiber = ChildOf parent -> (parent = 0, n = 3))
root45CellShape {end} cells n fiber found = case decEq @{fst fixtureDictionaries} n 3 of
  Yes Refl => replace {p = shape 3} (justInjective (trans (sym (activeChild3 cells)) found))
    (Refl, \parent, eq => (sym (cong readParent eq), Refl))
  No notThree => case decEq @{fst fixtureDictionaries} n 4 of
    Yes Refl => replace {p = shape 4} (justInjective (trans (sym (activeRoot4 cells)) found))
      (Refl, \parent, eq => absurd (rootCannotBeChild parent eq))
    No notFour => case decEq @{fst fixtureDictionaries} n 5 of
      Yes Refl => replace {p = shape 5} (justInjective (trans (sym (activeRoot5 cells)) found))
        (Refl, \parent, eq => absurd (rootCannotBeChild parent eq))
      No notFive => originalCellShape n fiber (trans (sym (otherAfter45 cells n notThree notFour notFive)) found)
  where
    0 shape : Nat -> Fiber Nat Bool (\key => Unit) Unit String -> Type
    shape actual cell = (dependencies (componentDependencies (fiberComponent cell)) = [],
      (parent : Nat) -> fiberParent cell = ChildOf parent -> (parent = 0, actual = 3))
    0 readParent : Parent Nat -> Nat
    readParent Root = 0
    readParent (ChildOf p) = p
    0 rootCannotBeChild : (p : Nat) -> (the (Parent Nat) Root) = ChildOf p -> Void
    rootCannotBeChild _ Refl impossible
