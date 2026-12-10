module DGamma.L2R36SupportGraph

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R34Protocol
import DGamma.L2R35OriginalSupport
import DGamma.L2R36SiblingCells
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Exhaust the occupied-child and provider-consumer cases by reading
||| each actual occupied cell. Activity of Child3 does not change its
||| empty dependency declaration or its ChildOf 0 pointer.
export
0 finishedSiblingCellShape : {0 end : SystemState Nat Bool (\key => Unit) Unit String} ->
  (0 cells : SiblingFinishedCells end) -> (n : Nat) -> (fiber : Fiber Nat Bool (\key => Unit) Unit String) ->
  (0 found : lookupFiber @{fst fixtureDictionaries} n (registry end) = Just fiber) ->
  (dependencies (componentDependencies (fiberComponent fiber)) = [],
    (parent : Nat) -> fiberParent fiber = ChildOf parent -> (parent = 0, n = 3))
finishedSiblingCellShape {end} cells n fiber found = dispatch
  (decEq @{fst fixtureDictionaries} n 3)
  where
    0 neutral : Fiber Nat Bool (\key => Unit) Unit String
    neutral = setFiberLifecycle (freshFiber (siblingProgram []) (ChildOf 0)) (Active id EmptyView)
    0 readParent : Parent Nat -> Nat
    readParent Root = 0
    readParent (ChildOf parent) = parent
    0 dispatch : Dec (n = 3) -> (dependencies (componentDependencies (fiberComponent fiber)) = [],
      (parent : Nat) -> fiberParent fiber = ChildOf parent -> (parent = 0, n = 3))
    dispatch (No distinct) = originalCellShape n fiber (trans (sym (otherFinishedCell cells n distinct)) found)
    dispatch (Yes atThree) = replace
      {p = \cell => (dependencies (componentDependencies (fiberComponent cell)) = [],
        (parent : Nat) -> fiberParent cell = ChildOf parent -> (parent = 0, n = 3))}
      (justInjective (trans (sym (finishedChildCell cells))
        (replace {p = \name => lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String}
          {value = \k => Unit} @{fst fixtureDictionaries} name (registry end) = Just fiber} atThree found)))
      (Refl, \parent, eq => (sym (cong readParent eq), atThree))
