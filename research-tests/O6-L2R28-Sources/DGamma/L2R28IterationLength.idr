module DGamma.L2R28IterationLength

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Iteration
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R26WordBirth
import DGamma.L2R27Program
import DGamma.L2R27Native
import DGamma.L2R27Source
import DGamma.L2R27NativeCrossing
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Count arbitrary admitted native moves, with no phase requirement on
||| the intermediate trails, exactly as in the original relation.
public export
0 nativeIterationSteps : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, oldFinal, finalState : SystemState name key value world error} ->
  {old : Transitions initial oldFinal} -> {new : Transitions initial finalState} ->
  {ne : DecEq name} -> {ke : DecEq key} ->
  {oldTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value old} ->
  {newTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value new} ->
  DistanceIteration ne ke oldTrail newTrail -> Nat
nativeIterationSteps (IterationDone _) = Z
nativeIterationSteps (IterationMove _ remaining) = S (nativeIterationSteps remaining)

||| Native exact-one accounting through every chosen step, including steps
||| whose target cannot carry the stronger old phase family.
export
0 iterationConservesStepBudget : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, oldFinal, finalState : SystemState name key value world error} ->
  {old : Transitions initial oldFinal} -> {new : Transitions initial finalState} ->
  {ne : DecEq name} -> {ke : DecEq key} ->
  {oldTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value old} ->
  {newTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value new} ->
  (it : DistanceIteration ne ke oldTrail newTrail) ->
  totalDistance ne ke oldTrail = nativeIterationSteps it + totalDistance ne ke newTrail
iterationConservesStepBudget (IterationDone _) = Refl
iterationConservesStepBudget (IterationMove move remaining) =
  trans (beforeDistanceEquation move) (trans (dropsExactlyOne move)
    (cong S (trans (sym (afterDistanceEquation move)) (iterationConservesStepBudget remaining))))

||| On the original licensed run, every old zero endpoint requires exactly
||| two admitted hops. This is not a classification of their native words.
export
0 registeredZeroCostsTwoHops : {finalState : SystemState Nat Bool (\key => Unit) Unit String} ->
  {new : Transitions (registeredState 0) finalState} ->
  {newTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) new} ->
  (it : DistanceIteration (fst fixtureDictionaries) (snd fixtureDictionaries) registeredTrail newTrail) ->
  (0 zero : totalDistance (fst fixtureDictionaries) (snd fixtureDictionaries) newTrail = 0) ->
  nativeIterationSteps it = 2
registeredZeroCostsTwoHops it zero = sym (trans (sym (originTotal))
  (trans (iterationConservesStepBudget it)
    (trans (cong (nativeIterationSteps it +) zero) (plusZeroRightNeutral (nativeIterationSteps it)))))
  where
    0 originTotal : totalDistance (fst fixtureDictionaries) (snd fixtureDictionaries) registeredTrail = 2
    originTotal = Refl
