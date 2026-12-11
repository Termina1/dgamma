module DGamma.R224LegacySourceMacro

import DGamma.CP3
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.Core
import DGamma.Coeffects
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19OperationalAssemblySpike
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.R222MacroOccurrence
import DGamma.R222MacroEndpoint
import DGamma.R224LegacyCoordinates
import DGamma.R224LegacyPhysical
import DGamma.R224LegacyEndpoint
import DGamma.R224LegacySyntax
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Convert the old producer's exact step, retaining its physical
||| nonempty chain, its endpoint and its separate literal input relation.
export
0 legacyStepBoundary :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> {protocol : RegistrationProtocol key value world error} ->
  {sourceOrder, targetOrder : List name} -> {swap : AdjacentActorOrderSwap name sourceOrder targetOrder} ->
  {first, end : SystemState name key value world error} -> {source : Transitions first end} ->
  {blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source} ->
  {premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source} ->
  {safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises} ->
  (step : OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks premises safety) ->
  MacroBoundaryKernel name key world error value nameEq keyEq identityNameBijection
    (legacyChainCoordinates (wholeBlockFiniteDerivation (blockSwapWholeDerivation step))) source (blockSwapTrace step)
legacyStepBoundary nameEq keyEq step = MkMacroBoundaryKernel
  (legacyChainTransport (wholeBlockFiniteDerivation (blockSwapWholeDerivation step)))
  (blockSwapSameExternalInputs step)
  (legacyIdentityEndpoint nameEq keyEq (blockSwapEndpoint step))

||| Total on the stated source grammar. The actual old assembler provides
||| the reached trace, its target decomposition and complete replay bundle;
||| the new kernel is indexed by exactly that returned step. This makes no
||| claim of success on forced-root or owned-child control grammars.
export
0 sourceLegacyMacro :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, end : SystemState name key value world error} -> (source : Transitions first end) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  ((a : name) -> (member : Elem a sourceOrder) -> legacyBodySyntax (blockActorOnly (decomposedBlock blocks a member)) = True) ->
  (step : OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks premises safety **
    MacroBoundaryKernel name key world error value nameEq keyEq identityNameBijection
      (legacyChainCoordinates (wholeBlockFiniteDerivation (blockSwapWholeDerivation step))) source (blockSwapTrace step))
sourceLegacyMacro {name} {key} {world} {error} {value}
  nameEq keyEq protocol swap source blocks premises safety unique syntax =
    pack (o19ActualOperationalBlockSwap nameEq keyEq protocol swap source blocks premises safety unique
      (\actor, member => legacyBodyFromSyntax (blockActorOnly (decomposedBlock blocks actor member)) (syntax actor member)))
  where
    0 pack :
      (step : OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks premises safety) ->
      (reached : OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks premises safety **
        MacroBoundaryKernel name key world error value nameEq keyEq identityNameBijection
          (legacyChainCoordinates (wholeBlockFiniteDerivation (blockSwapWholeDerivation reached))) source (blockSwapTrace reached))
    pack step = (step ** legacyStepBoundary nameEq keyEq step)

||| Migrate the old local-origin consumer: if a reached hit is at the
||| transported coordinate of an original segment hit, its old all-action
||| origin lies in that very segment. No old O19ForwardLocalHit is needed.
export
0 legacyOriginOrdinalFold :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {sourceOrder, targetOrder : List name} -> {swap : AdjacentActorOrderSwap name sourceOrder targetOrder} ->
  {first, end, enter, exit : SystemState name key value world error} -> {source : Transitions first end} ->
  {blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source} ->
  {premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source} ->
  {safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises} ->
  (step : OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks premises safety) ->
  {segment : Transitions enter exit} -> {a, b : Action name key value world error} ->
  (original : LocatedActionOccurrence a source) -> (reached : LocatedActionOccurrence b (blockSwapTrace step)) ->
  OccursIn (locatedTransition original) segment ->
  locatedActionOrdinal reached = locatedActionOrdinal (arrivedOccurrence (toMacroRight
    (macroEdgeOccurrences (legacyStepBoundary nameEq keyEq step)) original)) ->
  OccursIn (locatedTransition (replayActionOrigin (finiteDerivationOccurrenceCorrespondence
    (wholeBlockFiniteDerivation (blockSwapWholeDerivation step))) reached)) segment
legacyOriginOrdinalFold {name} {key} {world} {error} {value} {nameEq} {keyEq} {source} step original reached member exact =
  finish (wholeBlockFiniteDerivation (blockSwapWholeDerivation step)) original reached member
    (trans exact (arrivedOrdinal (toMacroRight (macroEdgeOccurrences (legacyStepBoundary nameEq keyEq step)) original)))
  where
    0 finish :
      (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source (blockSwapTrace step)) ->
      (original : LocatedActionOccurrence a source) -> (reached : LocatedActionOccurrence b (blockSwapTrace step)) ->
      OccursIn (locatedTransition original) segment ->
      locatedActionOrdinal reached = renameForward (legacyChainCoordinates chain) (locatedActionOrdinal original) ->
      OccursIn (locatedTransition (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) reached)) segment
    finish chain original reached member mapped = compareAt
      (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) reached)
      (trans (legacyChainOriginOrdinal chain reached)
        (trans (cong (renameBackward (legacyChainCoordinates chain)) mapped)
          (renameLeftInverse (legacyChainCoordinates chain) (locatedActionOrdinal original))))
      where
        0 compareAt : (origin : LocatedActionOccurrence b source) ->
          locatedActionOrdinal origin = locatedActionOrdinal original -> OccursIn (locatedTransition origin) segment
        compareAt origin site = o19SamePhysicalMember
          (replace {p = \n => O19PhysicalAt (locatedTransition origin) n source} site (o19LocatedPhysical origin))
          (o19LocatedPhysical original) member

||| Typed forward birth on the physical image of the supplied occurrence.
||| Name, parent constructor/payload and component stay literal, and the
||| ordinal-based stamp is computed on the actual returned edge.
export
0 legacyForwardReachedBirth :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> {protocol : RegistrationProtocol key value world error} ->
  {sourceOrder, targetOrder : List name} -> {swap : AdjacentActorOrderSwap name sourceOrder targetOrder} ->
  {first, end : SystemState name key value world error} -> {source : Transitions first end} ->
  {blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source} ->
  {premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source} ->
  {safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises} ->
  (step : OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks premises safety) ->
  {n : name} -> (parent : Parent name) -> {component : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert n parent component) source) ->
  (arrived : LocatedActionOccurrence (OInsert n parent component) (blockSwapTrace step) **
    (locatedActionOrdinal arrived = locatedActionOrdinal (arrivedOccurrence (toMacroRight
      (macroEdgeOccurrences (legacyStepBoundary nameEq keyEq step)) birth)),
     transitionTag (locatedTransition arrived) = transitionTag (locatedTransition birth),
     generationForward (macroGenerationMap identityNameBijection
       (legacyChainCoordinates (wholeBlockFiniteDerivation (blockSwapWholeDerivation step))))
       (locatedRegistrationGeneration birth) = locatedRegistrationGeneration arrived))
legacyForwardReachedBirth nameEq keyEq step Root birth =
  macroForwardBirth identityNameBijection (legacyChainCoordinates (wholeBlockFiniteDerivation (blockSwapWholeDerivation step)))
    (macroEdgeOccurrences (legacyStepBoundary nameEq keyEq step)) birth
legacyForwardReachedBirth nameEq keyEq step (ChildOf parent) birth =
  macroForwardBirth identityNameBijection (legacyChainCoordinates (wholeBlockFiniteDerivation (blockSwapWholeDerivation step)))
    (macroEdgeOccurrences (legacyStepBoundary nameEq keyEq step)) birth

||| Typed backward birth on the physical image of the supplied occurrence.
||| Name, parent constructor/payload and component stay literal, and the
||| ordinal-based stamp is computed on the actual returned edge.
export
0 legacyBackwardReachedBirth :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> {protocol : RegistrationProtocol key value world error} ->
  {sourceOrder, targetOrder : List name} -> {swap : AdjacentActorOrderSwap name sourceOrder targetOrder} ->
  {first, end : SystemState name key value world error} -> {source : Transitions first end} ->
  {blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source} ->
  {premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source} ->
  {safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises} ->
  (step : OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks premises safety) ->
  {n : name} -> (parent : Parent name) -> {component : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert n parent component) (blockSwapTrace step)) ->
  (arrived : LocatedActionOccurrence (OInsert n parent component) source **
    (locatedActionOrdinal arrived = locatedActionOrdinal (arrivedOccurrence (toMacroLeft
      (macroEdgeOccurrences (legacyStepBoundary nameEq keyEq step)) birth)),
     transitionTag (locatedTransition arrived) = transitionTag (locatedTransition birth),
     generationBackward (macroGenerationMap identityNameBijection
       (legacyChainCoordinates (wholeBlockFiniteDerivation (blockSwapWholeDerivation step))))
       (locatedRegistrationGeneration birth) = locatedRegistrationGeneration arrived))
legacyBackwardReachedBirth nameEq keyEq step Root birth =
  macroBackwardBirth identityNameBijection (legacyChainCoordinates (wholeBlockFiniteDerivation (blockSwapWholeDerivation step)))
    (macroEdgeOccurrences (legacyStepBoundary nameEq keyEq step)) birth
legacyBackwardReachedBirth nameEq keyEq step (ChildOf parent) birth =
  macroBackwardBirth identityNameBijection (legacyChainCoordinates (wholeBlockFiniteDerivation (blockSwapWholeDerivation step)))
    (macroEdgeOccurrences (legacyStepBoundary nameEq keyEq step)) birth

||| Stamp agreement on the two typed occurrences actually returned by the
||| two folds, in both orders. Not identity of proof terms or transitions.
export
0 legacyReachedBirthInverse :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> {protocol : RegistrationProtocol key value world error} ->
  {sourceOrder, targetOrder : List name} -> {swap : AdjacentActorOrderSwap name sourceOrder targetOrder} ->
  {first, end : SystemState name key value world error} -> {source : Transitions first end} ->
  {blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source} ->
  {premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source} ->
  {safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises} ->
  (step : OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks premises safety) ->
  {n : name} -> (parent : Parent name) -> {component : Component key value world error} ->
  ((birth : LocatedActionOccurrence (OInsert n parent component) source) ->
    locatedRegistrationGeneration (fst (legacyBackwardReachedBirth nameEq keyEq step parent
      (fst (legacyForwardReachedBirth nameEq keyEq step parent birth)))) = locatedRegistrationGeneration birth,
   (birth : LocatedActionOccurrence (OInsert n parent component) (blockSwapTrace step)) ->
    locatedRegistrationGeneration (fst (legacyForwardReachedBirth nameEq keyEq step parent
      (fst (legacyBackwardReachedBirth nameEq keyEq step parent birth)))) = locatedRegistrationGeneration birth)
legacyReachedBirthInverse nameEq keyEq step parent =
  (\birth => leftReturn (macroGenerationMap identityNameBijection (legacyChainCoordinates (wholeBlockFiniteDerivation (blockSwapWholeDerivation step))))
    (locatedRegistrationGeneration birth)
    (snd (snd (snd (legacyForwardReachedBirth nameEq keyEq step parent birth))))
    (snd (snd (snd (legacyBackwardReachedBirth nameEq keyEq step parent
      (fst (legacyForwardReachedBirth nameEq keyEq step parent birth)))))),
   \birth => rightReturn (macroGenerationMap identityNameBijection (legacyChainCoordinates (wholeBlockFiniteDerivation (blockSwapWholeDerivation step))))
    (locatedRegistrationGeneration birth)
    (snd (snd (snd (legacyBackwardReachedBirth nameEq keyEq step parent birth))))
    (snd (snd (snd (legacyForwardReachedBirth nameEq keyEq step parent
      (fst (legacyBackwardReachedBirth nameEq keyEq step parent birth)))))))
  where
    0 leftReturn : (maps : RegistrationGenerationBijection name) -> (start : RegistrationGeneration name) ->
      {middle, returned : RegistrationGeneration name} ->
      generationForward maps start = middle -> generationBackward maps middle = returned -> returned = start
    leftReturn maps start outgoing incoming = trans (sym incoming)
      (trans (cong (generationBackward maps) (sym outgoing)) (generationLeftInverse maps start))

    0 rightReturn : (maps : RegistrationGenerationBijection name) -> (start : RegistrationGeneration name) ->
      {middle, returned : RegistrationGeneration name} ->
      generationBackward maps start = middle -> generationForward maps middle = returned -> returned = start
    rightReturn maps start outgoing incoming = trans (sym incoming)
      (trans (cong (generationForward maps) (sym outgoing)) (generationRightInverse maps start))
