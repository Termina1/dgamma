module DGamma.R226LegacyPairCursor

import DGamma.CP3
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianColumnsSpike
import DGamma.CP5O19ActualCartesianSpike
import DGamma.CP5O19ReachedBlocksSpike
import DGamma.CP5O19ReachedDecompositionSpike
import DGamma.R224LegacySyntax
import DGamma.R226TwoWindowDecomposition
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| This is an actor-order restriction only; it imposes no physical trace size.
public export
swapOnlyPair : {name : Type} -> (left, right : name) -> Not (left = right) ->
  AdjacentActorOrderSwap name [left, right] [right, left]
swapOnlyPair left right distinct = MkAdjacentActorOrderSwap [] left right [] Refl Refl distinct

||| Every field belongs to the ORIGINAL trace or list. In particular no
||| reached window, decomposition, or successful target replay is a premise.
public export
record LegacyPairSource
  (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (keyEq : DecEq key)
  (protocol : RegistrationProtocol key value world error)
  (left, right : name)
  {initial, sourceLast : SystemState name key value world error}
  (source : Transitions initial sourceLast) where
  constructor MkLegacyPairSource
  0 pairDistinct : Not (left = right)
  0 pairSourceBlocks : ActorBlockDecomposition name key world error value nameEq keyEq [left, right] source
  0 pairSourcePremises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source
  0 pairSourceSafety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq
    (swapOnlyPair left right pairDistinct) source pairSourceBlocks pairSourcePremises
  0 pairSourceUnique : UniqueRawNameInsertions name key world error value nameEq keyEq source
  0 pairSourceLegacySyntax : (actor : name) -> (member : Elem actor [left, right]) ->
    legacyBodySyntax (blockActorOnly (decomposedBlock pairSourceBlocks actor member)) = True

||| Source syntax is the only restricted-domain premise added to old safety.
public export
0 pairLegacyBodies :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {left, right : name} -> {initial, sourceLast : SystemState name key value world error} ->
  (source : Transitions initial sourceLast) ->
  (input : LegacyPairSource name key world error value nameEq keyEq protocol left right source) ->
  (actor : name) -> (member : Elem actor [left, right]) ->
  LegacyActorOnly actor (blockBody (decomposedBlock (pairSourceBlocks input) actor member))
pairLegacyBodies _ _ _ _ input actor member =
  legacyBodyFromSyntax (blockActorOnly (decomposedBlock (pairSourceBlocks input) actor member))
    (pairSourceLegacySyntax input actor member)

||| The exact cursor computed from the existing authentic Cartesian producer.
public export
0 pairActualCursor :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {left, right : name} -> {initial, sourceLast : SystemState name key value world error} ->
  (source : Transitions initial sourceLast) ->
  (input : LegacyPairSource name key world error value nameEq keyEq protocol left right source) ->
  O19ReachedCursor name key world error value protocol nameEq keyEq source
pairActualCursor nameEq keyEq protocol {left} {right} source input =
  columnCursor (o19CartesianActualBlocks nameEq keyEq protocol (swapOnlyPair left right (pairDistinct input)) source
    (pairSourceBlocks input) (pairSourcePremises input) (pairSourceSafety input) (pairSourceUnique input)
    (pairLegacyBodies nameEq keyEq protocol source input left (safetyLeftInOrder (pairSourceSafety input)))
    (pairLegacyBodies nameEq keyEq protocol source input right (safetyRightInOrder (pairSourceSafety input))))

||| The NEW nominal result really selects the right and left windows of the
||| computed run. Coverage is independent of which records are selected.
public export
0 pairActualNominal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {left, right : name} -> {initial, sourceLast : SystemState name key value world error} ->
  (source : Transitions initial sourceLast) ->
  (input : LegacyPairSource name key world error value nameEq keyEq protocol left right source) ->
  ActorBlockDecomposition name key world error value nameEq keyEq [right, left]
    (cursorTrace (pairActualCursor nameEq keyEq protocol source input))
pairActualNominal nameEq keyEq protocol {left} {right} source input =
  twoWindowNominal
    (o19ActualRightLocatedBlock nameEq keyEq protocol (swapOnlyPair left right (pairDistinct input)) source
    (pairSourceBlocks input) (pairSourcePremises input) (pairSourceSafety input) (pairSourceUnique input)
    (pairLegacyBodies nameEq keyEq protocol source input))
    (o19ActualLeftLocatedBlock nameEq keyEq protocol (swapOnlyPair left right (pairDistinct input)) source
    (pairSourceBlocks input) (pairSourcePremises input) (pairSourceSafety input) (pairSourceUnique input)
    (pairLegacyBodies nameEq keyEq protocol source input))
    (\equal => pairDistinct input (sym equal))
    (o19ActualMovedBlocksOrdered nameEq keyEq protocol (swapOnlyPair left right (pairDistinct input)) source
    (pairSourceBlocks input) (pairSourcePremises input) (pairSourceSafety input) (pairSourceUnique input)
    (pairLegacyBodies nameEq keyEq protocol source input))
    (o19ActualTargetLifecycleCoverage nameEq keyEq protocol (swapOnlyPair left right (pairDistinct input)) source
    (pairSourceBlocks input) (pairSourcePremises input) (pairSourceSafety input) (pairSourceUnique input)
    (pairLegacyBodies nameEq keyEq protocol source input))
