module DGamma.CP5PrintedDef60

import DGamma.Coeffects
import DGamma.Core
import DGamma.Effects
import DGamma.Unified

%default total
%unbound_implicits off

||| Successful branch of Def. 51/60. `registration` is the component
||| named by a registering iteration, not its raw catalogue tag.
public export
record PrintedYield (state, stage, component : Type) where
  constructor MkPrintedYield
  yieldedState : state
  yieldedInverse : PartialMap state
  yieldedNext : Maybe stage
  yieldedRegistration : Maybe component

||| Least continuation closure from (54); no requirement that a continuation
||| was ever dispatched in the execution that introduced the iterator.
public export
data PrintedReach : {state, stage, component : Type} ->
  (step : stage -> state -> Maybe (PrintedYield state stage component)) ->
  (seed, current : stage) -> Type where
  PrintedRoot : {0 state, stage, component : Type} ->
    {0 step : stage -> state -> Maybe (PrintedYield state stage component)} ->
    {0 seed : stage} -> PrintedReach step seed seed
  PrintedContinue : {0 state, stage, component : Type} ->
    {0 step : stage -> state -> Maybe (PrintedYield state stage component)} ->
    {0 seed, current, next : stage} -> PrintedReach step seed current ->
    (origin : state) -> (result : PrintedYield state stage component) ->
    step current origin = Just result -> yieldedNext result = Just next ->
    PrintedReach step seed next

||| The two sets of generators in (54), with identity and composition.
||| No Table-1 edits or accumulated unloads are additional generators.
public export
data PrintedMonoid : {state, stage, component : Type} ->
  (step : stage -> state -> Maybe (PrintedYield state stage component)) ->
  (seed : stage) -> Type where
  PrintedIdentity : {0 state, stage, component : Type} ->
    {0 step : stage -> state -> Maybe (PrintedYield state stage component)} ->
    {0 seed : stage} -> PrintedMonoid step seed
  PrintedForward : {0 state, stage, component : Type} ->
    {0 step : stage -> state -> Maybe (PrintedYield state stage component)} ->
    {0 seed : stage} -> (current : stage) ->
    (0 reach : PrintedReach step seed current) -> PrintedMonoid step seed
  PrintedInverse : {0 state, stage, component : Type} ->
    {0 step : stage -> state -> Maybe (PrintedYield state stage component)} ->
    {0 seed : stage} -> (current : stage) ->
    (0 reach : PrintedReach step seed current) -> (origin : state) -> PrintedMonoid step seed
  PrintedCompose : {0 state, stage, component : Type} ->
    {0 step : stage -> state -> Maybe (PrintedYield state stage component)} ->
    {0 seed : stage} -> PrintedMonoid step seed -> PrintedMonoid step seed -> PrintedMonoid step seed

public export
runPrintedMonoid : {state, stage, component : Type} ->
  {step : stage -> state -> Maybe (PrintedYield state stage component)} ->
  {0 seed : stage} -> PrintedMonoid step seed -> PartialMap state
runPrintedMonoid PrintedIdentity = partialIdentity
runPrintedMonoid {step} (PrintedForward current _) = \probe =>
  map yieldedState (step current probe)
runPrintedMonoid {step} (PrintedInverse current _ origin) = \probe =>
  case step current origin of
    Nothing => Nothing
    Just result => yieldedInverse result probe
runPrintedMonoid {step} (PrintedCompose after before) =
  partialCompose (runPrintedMonoid {step} after) (runPrintedMonoid {step} before)

||| Equation (55) observes the inverse, continuation and registering
||| component, not the forward output or the payload of an L-Raise.
public export
data PrintedYieldRelated : (state, stage, component : Type) ->
  Equivalence state -> Equivalence stage ->
  Maybe (PrintedYield state stage component) ->
  Maybe (PrintedYield state stage component) -> Type where
  NeitherPrintedYield : {0 state, stage, component : Type} ->
    {0 stateEq : Equivalence state} -> {0 stageEq : Equivalence stage} ->
    PrintedYieldRelated state stage component stateEq stageEq Nothing Nothing
  BothPrintedYields : {0 state, stage, component : Type} ->
    {0 stateEq : Equivalence state} -> {0 stageEq : Equivalence stage} ->
    {0 left, right : PrintedYield state stage component} ->
    PartialMapsEquivalent stateEq (yieldedInverse left) (yieldedInverse right) ->
    MaybeRelated stage (relation stageEq) (yieldedNext left) (yieldedNext right) ->
    yieldedRegistration left = yieldedRegistration right ->
    PrintedYieldRelated state stage component stateEq stageEq (Just left) (Just right)

public export
PrintedStable : {state, stage, component : Type} ->
  Equivalence state -> Equivalence stage ->
  (step : stage -> state -> Maybe (PrintedYield state stage component)) ->
  (current : stage) -> PartialMap state -> state -> Type
PrintedStable {state} {stage} {component} eq nextEq step current foreign origin =
  case foreign origin of
    Nothing => Unit
    Just moved => PrintedYieldRelated state stage component eq nextEq
      (step current moved) (step current origin)

||| For a family indexed by the names ever inserted, testing all ordered
||| distinct pairs supplies both yield directions of (55).
public export
record PrintedPairwise (name, state, stage, component : Type)
  (stateEq : Equivalence state) (nextEq : Equivalence stage)
  (installed : name -> stage -> Type)
  (step : name -> stage -> state -> Maybe (PrintedYield state stage component)) where
  constructor MkPrintedPairwise
  0 printedCommute : (left, right : name) -> Not (left = right) ->
    (leftSeed, rightSeed : stage) -> installed left leftSeed -> installed right rightSeed ->
    (ls : PrintedMonoid (step left) leftSeed) -> (rs : PrintedMonoid (step right) rightSeed) ->
    PartialCommute stateEq (runPrintedMonoid ls) (runPrintedMonoid rs)
  0 printedStable : (left, right : name) -> Not (left = right) ->
    (leftSeed, rightSeed, current : stage) -> installed left leftSeed -> installed right rightSeed ->
    (0 reach : PrintedReach (step left) leftSeed current) ->
    (foreign : PrintedMonoid (step right) rightSeed) -> (origin : state) ->
    PrintedStable stateEq nextEq (step left) current (runPrintedMonoid foreign) origin
