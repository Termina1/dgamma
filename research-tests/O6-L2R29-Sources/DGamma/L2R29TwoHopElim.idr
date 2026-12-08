module DGamma.L2R29TwoHopElim

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R6Iteration
import DGamma.L2R28IterationLength
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Eliminate an arbitrary two-move iteration into its two literally linked
||| edges. Abstract indices avoid elimination against a computed origin.
export
0 onExactlyTwoMoves : {name, key, world, error, result : Type} -> {value : key -> Type} ->
  {initial, start, end : SystemState name key value world error} ->
  {startRun : Transitions initial start} -> {endRun : Transitions initial end} ->
  {old : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value startRun} ->
  {final : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value endRun} ->
  {ne : DecEq name} -> {ke : DecEq key} ->
  (it : DistanceIteration ne ke old final) ->
  (0 countTwo : nativeIterationSteps it = 2) ->
  (0 use : {middle : SystemState name key value world error} -> {middleRun : Transitions initial middle} ->
    {mid : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value middleRun} ->
    AdmittedDistanceMove name key world error value ne ke old mid ->
    AdmittedDistanceMove name key world error value ne ke mid final -> result) -> result
onExactlyTwoMoves (IterationDone _) countTwo use = absurd countTwo
onExactlyTwoMoves (IterationMove _ (IterationDone _)) countTwo use = absurd (injective countTwo)
onExactlyTwoMoves (IterationMove first (IterationMove second (IterationDone _))) _ use = use first second
onExactlyTwoMoves (IterationMove _ (IterationMove _ (IterationMove _ _))) countTwo use = absurd (injective (injective countTwo))
