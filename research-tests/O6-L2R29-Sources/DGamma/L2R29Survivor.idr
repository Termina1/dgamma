module DGamma.L2R29Survivor

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R6Iteration
import DGamma.L2R6Anchors
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R23ChainWord
import DGamma.L2R24Lifetime
import DGamma.L2R26WordBirth
import DGamma.L2R27Program
import DGamma.L2R27Native
import DGamma.L2R27Source
import DGamma.L2R28ExactWords
import DGamma.L2R28IntervalObstruction
import DGamma.L2R28IterationLength
import DGamma.L2R29PhysicalWord
import DGamma.L2R29MoveCut
import DGamma.L2R29Occupancy
import DGamma.L2R29TwoCuts
import DGamma.L2R29TwoHopElim
import Data.Fin
import Data.List
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Only for a real SECOND admitted move, consuming its OWN cut guard at
||| the fixture Eq. The state comes from its own physical prefix, not from
||| another copy of a run or from a claim about all writer dictionaries.
export
0 secondMoveCannotCrossOccupiedB : {middle, final : SystemState Nat Bool (\key => Unit) Unit String} ->
  {middleRun : Transitions (registeredState 0) middle} -> {endRun : Transitions (registeredState 0) final} ->
  {mid : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) middleRun} ->
  {endpoint : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) endRun} ->
  (step : AdmittedDistanceMove Nat Bool Unit String (\key => Unit)
    (fst fixtureDictionaries) (snd fixtureDictionaries) mid endpoint) ->
  (0 middleWord : nativeActionWord mid = swapAdjacentAt 9 registeredLabels) ->
  (0 atTen : length (prefixWord step) = 10) -> Void
secondMoveCannotCrossOccupiedB {endpoint} step middleWord atTen =
  liveDeclarationContradictsFree (fst fixtureDictionaries) (snd fixtureDictionaries)
    (actionBeforeState (movedBirthOccurrence step)) 2 (ChildOf 0) (anchorComponent False) (anchorComponent False)
    retained Refl
    (moveFreeForReadBirth step 10 atTen (ORemove 2) 5 (anchorComponent False)
      (trans (cong (take 2 . drop 10) middleWord) Refl))
  where
    0 apart : Not (the Nat 2 = 4)
    apart Refl impossible
    0 candidateWord : nativeActionWord endpoint = swapAdjacentAt 10 (swapAdjacentAt 9 registeredLabels)
    candidateWord = trans (moveUpdatesPhysicalWord step 10 atTen) (cong (swapAdjacentAt 10) middleWord)
    0 retained : declarationAt (fst fixtureDictionaries) 2 (actionBeforeState (movedBirthOccurrence step)) =
      Just (ChildOf 0, anchorComponent False)
    retained = declarationFromWordBirth (fst fixtureDictionaries) 2 (ChildOf 0) (anchorComponent False)
      [registeredAction 0, registeredAction 1, registeredAction 2, registeredAction 3]
      [registeredAction 5, registeredAction 6, registeredAction 7, registeredAction 8, registeredAction 10]
      (readExactChain (beforeActionOccurrence (movedBirthOccurrence step)))
      (trans (physicalBirthPrefix endpoint (movedBirthOccurrence step) 10 (trans (movedBirthOrdinalExact step) atTen))
        (trans (cong (take 10) candidateWord) Refl))
      [Left (\eq => absurd eq), Left (\eq => absurd eq), Left (\eq => absurd eq), Right Refl, Left apart]

||| For two actual old moves the only surviving WORD is the Retire2 branch.
||| No equality of the independent native registries or states is asserted.
export
0 registeredTwoMoveSurvivor : {middle, final : SystemState Nat Bool (\key => Unit) Unit String} ->
  {middleRun : Transitions (registeredState 0) middle} -> {endRun : Transitions (registeredState 0) final} ->
  {mid : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) middleRun} ->
  {endpoint : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) endRun} ->
  (first : AdmittedDistanceMove Nat Bool Unit String (\key => Unit)
    (fst fixtureDictionaries) (snd fixtureDictionaries) registeredTrail mid) ->
  (second : AdmittedDistanceMove Nat Bool Unit String (\key => Unit)
    (fst fixtureDictionaries) (snd fixtureDictionaries) mid endpoint) ->
  nativeActionWord endpoint = bothRawSwapsWord
registeredTwoMoveSurvivor {mid} first second = case registeredTwoMoveCuts first second of
  (atNine, Left atEight) => trans (moveUpdatesPhysicalWord second 8 atEight)
    (trans (cong (swapAdjacentAt 8) (middleWord atNine)) Refl)
  (atNine, Right atTen) => void (secondMoveCannotCrossOccupiedB second (middleWord atNine) atTen)
  where
    0 middleWord : (0 atNine : length (prefixWord first) = 9) -> nativeActionWord mid = swapAdjacentAt 9 registeredLabels
    middleWord atNine = trans (moveUpdatesPhysicalWord first 9 atNine) (cong (swapAdjacentAt 9) registeredLabelsExact)

||| The zero budget forces exactly two native moves, so every scalar-zero
||| endpoint realizes the surviving word. There is no middle phase premise.
export
0 registeredEveryZeroWord : {final : SystemState Nat Bool (\key => Unit) Unit String} ->
  {endRun : Transitions (registeredState 0) final} ->
  {endpoint : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) endRun} ->
  (it : DistanceIteration (fst fixtureDictionaries) (snd fixtureDictionaries) registeredTrail endpoint) ->
  (0 zero : totalDistance (fst fixtureDictionaries) (snd fixtureDictionaries) endpoint = 0) ->
  nativeActionWord endpoint = bothRawSwapsWord
registeredEveryZeroWord it zero = onExactlyTwoMoves it (registeredZeroCostsTwoHops it zero)
  (\first, second => registeredTwoMoveSurvivor first second)
