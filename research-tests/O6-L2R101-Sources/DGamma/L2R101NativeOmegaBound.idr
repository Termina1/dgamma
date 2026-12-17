module DGamma.L2R101NativeOmegaBound

import Data.DPair
import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R3Attached
import DGamma.L2R7CatalogBirth
import DGamma.L2R9OrdinalScan
import DGamma.L2R14PhaseRelease

%default total
%unbound_implicits off

||| The actual occurrence read from an omega hit is within its native tape.
||| No release-barrier or protected deletion result is used.
export
0 nativeOmegaBound : {name, key, world, error : Type} -> {value : key -> Type} ->
  {a, z : SystemState name key value world error} -> {tape : Transitions a z} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (seed : Component key value world error) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value tape) ->
  (slot : Nat) -> (0 found : Elem slot (releaseOrdinalScan ne ke seed trail)) -> LT slot (transitionCount tape)
nativeOmegaBound ne ke seed trail slot found = case phaseReleaseAtOrdinal ne ke seed trail slot found of
  ((actor ** release) ** ordinal) => replace {p = \n => LT n (transitionCount tape)} ordinal (locatedBirthBound (releaseOccurrence release))
