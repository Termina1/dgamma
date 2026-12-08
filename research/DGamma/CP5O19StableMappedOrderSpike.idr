module DGamma.CP5O19StableMappedOrderSpike

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19StableAlignmentSpike
import DGamma.CP5O19StableRootsSpike
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Exact restricted premise needed by list alignment, stated as an OPEN
||| intermediate producer target, not a new paper or CrossTrace hypothesis.
||| The mark is the LEFT actual capital's native block mark on both sides.
public export
0 LeftBearingTargetOrder : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {first, leftLast, rightLast : SystemState name key value world error} ->
  {left : Transitions first leftLast} -> {right : Transitions first rightLast} ->
  (same : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (lhs : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left) ->
  (rhs : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right) -> Type
LeftBearingTargetOrder same lhs rhs =
  bearingOrder (nativeBlockMarked (supportOrder (canonicalSchedule lhs))
    (decomposedBlock (canonicalActorBlockDecomposition lhs))) (supportOrder (canonicalSchedule lhs)) =
  bearingOrder (nativeBlockMarked (supportOrder (canonicalSchedule lhs))
    (decomposedBlock (canonicalActorBlockDecomposition lhs)))
    (map (renameBackward (currentNameBijection (endpointRenaming same))) (supportOrder (canonicalSchedule rhs)))

0 stableMapPreimage : {a, b : Type} -> (f : a -> b) -> (xs : List a) -> {y : b} ->
  Elem y (map f xs) -> (x : a ** (Elem x xs, f x = y))
stableMapPreimage f [] present = absurd present
stableMapPreimage f (x :: xs) Here = (x ** (Here, Refl))
stableMapPreimage f (x :: xs) (There later) = case stableMapPreimage f xs later of
  (original ** (whereIn, same)) => (original ** (There whereIn, same))
