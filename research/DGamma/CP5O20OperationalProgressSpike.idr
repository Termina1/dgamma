module DGamma.CP5O20OperationalProgressSpike

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceWorkMeasureSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19OperationalAssemblySpike
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.CP5O19LegacyRosterSpike
import DGamma.CP5O20SafeBlockSelectionSpike
import DGamma.CP5O20LinearExtensionSpike
import DGamma.CP5O20BlockMeasureSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5UniqueRawNameCanonicalCapital
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| One actual goal-oriented whole-block step with reached uniqueness and
||| exact GLOBAL decrease on the SAME choice. Every witness is erased.
||| This packet does not assert supported-reference order preservation or completeness.
public export
record O20OperationalProgress
  (name, key, world, error : Type) (value : key -> Type)
  (protocol : RegistrationProtocol key value world error)
  (nameEq : DecEq name) (keyEq : DecEq key) (sourceOrder, goalOrder : List name)
  {initial, finalState : SystemState name key value world error}
  (trace : Transitions initial finalState)
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder trace)
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq trace) where
  constructor MkO20OperationalProgress
  0 progressChoice : O20OrientedSafeSwap name key world error value protocol nameEq keyEq
    sourceOrder goalOrder trace blocks premises
  0 progressStep : OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq
    (chosenOrderSwap (orientedChoice progressChoice)) trace blocks premises (chosenSafety (orientedChoice progressChoice))
  0 progressUnique : UniqueRawNameInsertions name key world error value nameEq keyEq (blockSwapTrace progressStep)
  0 progressDecrease : (rankInversions (map (o20GoalRank nameEq goalOrder) sourceOrder) =
    S (rankInversions (map (o20GoalRank nameEq goalOrder) (chosenTargetOrder (orientedChoice progressChoice)))))

||| Realize one oriented safe choice in the actor-only literal-name fragment
||| of Lemma 71 (lines 2235–2261). The actual reached trace, replay bundle,
||| uniqueness and fixed-goal decrease all belong to this same step.
export
0 o20RealizeOrientedProgress :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, goalOrder : List name} ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder trace) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq trace) ->
  (choice : O20OrientedSafeSwap name key world error value protocol nameEq keyEq sourceOrder goalOrder trace blocks premises) ->
  ((selected : name) -> (member : Elem selected sourceOrder) ->
    LegacyActorOnly selected (blockBody (decomposedBlock blocks selected member))) ->
  (O20OperationalProgress name key world error value protocol nameEq keyEq sourceOrder goalOrder trace blocks premises)
o20RealizeOrientedProgress {name} {key} {world} {error} {value} {goalOrder}
  nameEq keyEq protocol trace blocks premises choice actorOnly =
    finish (o19ActualOperationalBlockSwap nameEq keyEq protocol
      (chosenOrderSwap (orientedChoice choice)) trace blocks premises
      (chosenSafety (orientedChoice choice)) (chosenSourceUnique (orientedChoice choice)) actorOnly)
  where
    0 finish : OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq
      (chosenOrderSwap (orientedChoice choice)) trace blocks premises (chosenSafety (orientedChoice choice)) ->
      O20OperationalProgress name key world error value protocol nameEq keyEq sourceOrder goalOrder trace blocks premises
    finish step = MkO20OperationalProgress choice step
      (blockSwapUniqueInsertions name key world error value protocol nameEq keyEq step
        (chosenSourceUnique (orientedChoice choice)))
      (o20ActorSwapMeasureDrop nameEq goalOrder (chosenOrderSwap (orientedChoice choice))
        (orientedGoalUnique choice) (orientedGoalReverse choice))

||| Search only for literal-name steps: the roster must pass the native body
||| check as well as the candidate passing safety and orientation. Nothing
||| promises neither a canonical order nor failure up to renaming.
export
0 o20SelectOperationalProgress :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) -> (sourceOrder, goalOrder : List name) ->
  (UniqueKeys goalOrder) ->
  {initial, finalState : SystemState name key value world error} -> (trace : Transitions initial finalState) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder trace) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq trace) ->
  (0 unique : UniqueRawNameInsertions name key world error value nameEq keyEq trace) ->
  (Maybe (O20OperationalProgress name key world error value protocol nameEq keyEq sourceOrder goalOrder trace blocks premises))
o20SelectOperationalProgress nameEq keyEq protocol sourceOrder goalOrder goalUnique trace blocks premises unique =
  checkLegacyRoster nameEq sourceOrder (decomposedBlock blocks) >>= \actorOnly =>
    map (\choice => o20RealizeOrientedProgress nameEq keyEq protocol trace blocks premises choice actorOnly)
      (o20SelectOrientedSafeBlocks nameEq keyEq protocol sourceOrder goalOrder goalUnique trace blocks premises unique)

0 gatedMapPresent : {a, b, c : Type} -> (gate : Maybe a) -> (candidate : Maybe b) ->
  (make : a -> b -> c) -> isJust gate = True -> isJust candidate = True ->
  isJust (gate >>= \witness => map (make witness) candidate) = True
gatedMapPresent Nothing candidate make Refl present impossible
gatedMapPresent (Just witness) Nothing make checked Refl impossible
gatedMapPresent (Just witness) (Just candidate) make checked present = Refl

||| Presence follows from both actual checks, without comparing their payloads.
export
0 o20OperationalSelectorPresent :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) -> (sourceOrder, goalOrder : List name) ->
  (goalUnique : UniqueKeys goalOrder) ->
  {initial, finalState : SystemState name key value world error} -> (trace : Transitions initial finalState) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder trace) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq trace) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq trace) ->
  isJust (checkLegacyRoster nameEq sourceOrder (decomposedBlock blocks)) = True ->
  isJust (o20SelectOrientedSafeBlocks nameEq keyEq protocol sourceOrder goalOrder goalUnique trace blocks premises unique) = True ->
  isJust (o20SelectOperationalProgress nameEq keyEq protocol sourceOrder goalOrder goalUnique trace blocks premises unique) = True
o20OperationalSelectorPresent nameEq keyEq protocol sourceOrder goalOrder goalUnique trace blocks premises unique checked present =
  gatedMapPresent (checkLegacyRoster nameEq sourceOrder (decomposedBlock blocks))
    (o20SelectOrientedSafeBlocks nameEq keyEq protocol sourceOrder goalOrder goalUnique trace blocks premises unique)
    (\actorOnly, choice => o20RealizeOrientedProgress nameEq keyEq protocol trace blocks premises choice actorOnly)
    checked present
