module DGamma.L2R36SupportAtCell

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4SupportSolution
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| An actual nonretired cell without dependencies is supported exactly
||| when its parent is supported (or unconditionally for a root).
export
0 computedSupportAtCell : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (n : name) ->
  (state : SystemState name key value world error) ->
  (fiber : Fiber name key value world error) -> (parent : Parent name) ->
  (0 read : lookupFiber {name} {key} {world} {error} {value} @{ne} n (registry state) = Just fiber) ->
  (0 actualParent : fiberParent fiber = parent) -> (0 live : retired fiber = False) ->
  (0 noDeps : dependencies (componentDependencies (fiberComponent fiber)) = []) ->
  isSupported @{ne} @{ke} n state = parentFromCandidate @{ne} parent (supportSet @{ne} @{ke} state)
computedSupportAtCell ne ke n state fiber Root read actualParent live noDeps =
  trans (supportSetIsSolution ne ke state n)
    (rewrite read in rewrite actualParent in rewrite live in rewrite noDeps in Refl)
computedSupportAtCell ne ke n state fiber (ChildOf parent) read actualParent live noDeps =
  trans (supportSetIsSolution ne ke state n)
    (rewrite read in rewrite actualParent in rewrite live in rewrite noDeps in
      boolAndRightTrue (isSupported @{ne} @{ke} parent state))
  where
    0 boolAndRightTrue : (present : Bool) -> present && True = present
    boolAndRightTrue False = Refl
    boolAndRightTrue True = Refl

||| The erased lookup equation proves that the computed support predicate
||| is false at an absent name, irrespective of past physical births.
export
0 computedSupportAtAbsent : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (n : name) ->
  (state : SystemState name key value world error) ->
  (0 read : lookupFiber {name} {key} {world} {error} {value} @{ne} n (registry state) = Nothing) ->
  isSupported @{ne} @{ke} n state = False
computedSupportAtAbsent ne ke n state read =
  trans (supportSetIsSolution ne ke state n) (rewrite read in Refl)
