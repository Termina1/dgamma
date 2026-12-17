module DGamma.R225LegacyLayoutProducer

import DGamma.Core
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianColumnsSpike
import DGamma.CP5O19ActualCartesianSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.CP5O19ReachedBlocksSpike
import DGamma.CP5O19ReachedDecompositionSpike
import DGamma.CP5O19OperationalAssemblySpike
import DGamma.R222MacroAdjacentLayout
import DGamma.R222MacroEndpoint
import DGamma.R222MacroOccurrence
import DGamma.R224LegacyCoordinates
import DGamma.R224LegacySyntax
import DGamma.R225ActualLegacySites
import DGamma.R225ActualLegacyLayout
import DGamma.R225LegacyLayoutOccurrence
import DGamma.R225LegacyLayoutSelection
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Joint legacy carrier on a single computed cursor, including the complete
||| reached decomposition and premises. Its explicit site view selects the
||| actual moved windows; no equality with an opaque decomposition field
||| or the older opaque operational return is asserted.
public export
record LegacyCursorLayoutResult
  (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (keyEq : DecEq key)
  (protocol : RegistrationProtocol key value world error)
  {sourceOrder, targetOrder : List name} (swap : AdjacentActorOrderSwap name sourceOrder targetOrder)
  {initial, sourceLast, reachedLast : SystemState name key value world error}
  (source : Transitions initial sourceLast) (reached : Transitions initial reachedLast)
  (abLeft : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorLeft swap) source)
  (abRight : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorRight swap) source)
  (coordinates : NameBijection Nat) where
  constructor MkLegacyCursorLayoutResult
  0 cursorLegacyDecomposition : ActorBlockDecomposition name key world error value nameEq keyEq targetOrder reached
  0 cursorLegacyPremises : ReplayInvariantBundle name key world error value protocol nameEq keyEq reached
  0 cursorLegacyMember : {n : name} -> O19SwapSite (actorPrefix swap) (actorLeft swap) (actorRight swap) (actorSuffix swap) n -> Elem n targetOrder
  0 cursorLegacyAtSite : {n : name} -> O19SwapSite (actorPrefix swap) (actorLeft swap) (actorRight swap) (actorSuffix swap) n ->
    LocatedOpenEpisodeBlock name key world error value nameEq keyEq n reached
  0 cursorLegacyInterval : MacroAdjacentLayout name key world error value nameEq keyEq abLeft abRight
    (cursorLegacyAtSite O19SiteRight) (cursorLegacyAtSite O19SiteLeft) coordinates
  0 cursorLegacyKernel : MacroBoundaryKernel name key world error value nameEq keyEq identityNameBijection coordinates source reached
  0 cursorLegacyInitialFixed : (n : name) -> (fiber : Fiber name key value world error) ->
    lookupFiber @{nameEq} n (registry initial) = Just fiber -> renameForward identityNameBijection n = n
  0 cursorLegacySupportEmpty : (n : name) -> Not (renameForward identityNameBijection n = n) -> Void

||| Assemble reached evidence together. The explicit two moved-site
||| clauses choose the exact native windows used by the layout. The outer
||| sites call the actual nominal selection with their genuine membership.
export
0 legacyCursorLayoutResult :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {initial, sourceFinal : SystemState name key value world error} -> (source : Transitions initial sourceFinal) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (legacyBlocks : (actor : name) -> (member : Elem actor sourceOrder) ->
    LegacyActorOnly actor (blockBody (decomposedBlock blocks actor member))) ->
  LegacyCursorLayoutResult name key world error value nameEq keyEq protocol swap source
    (cursorTrace (columnCursor (o19CartesianActualBlocks nameEq keyEq protocol swap source blocks premises safety unique
      (legacyBlocks (actorLeft swap) (safetyLeftInOrder safety))
      (legacyBlocks (actorRight swap) (safetyRightInOrder safety)))))
    (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))
    (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))
    (legacyChainCoordinates (cursorDerivation (columnCursor (o19CartesianActualBlocks nameEq keyEq protocol swap source blocks premises safety unique
      (legacyBlocks (actorLeft swap) (safetyLeftInOrder safety))
      (legacyBlocks (actorRight swap) (safetyRightInOrder safety))))))
legacyCursorLayoutResult {name} {key} {world} {error} {value} nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks =
  MkLegacyCursorLayoutResult
    (o19ActualTargetDecomposition nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks)
    (fst (o19ActualTargetPremises nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks))
    (legacySiteInTarget swap) atSite
    (legacyActualCursorLayout nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks)
    (legacyActualCursorKernel nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks)
    (\n, fiber, found => Refl) (\n, notFixed => notFixed Refl)
  where
    0 atSite : {n : name} -> O19SwapSite (actorPrefix swap) (actorLeft swap) (actorRight swap) (actorSuffix swap) n ->
      LocatedOpenEpisodeBlock name key world error value nameEq keyEq n (cursorTrace (columnCursor (o19CartesianActualBlocks nameEq keyEq protocol swap source blocks premises safety unique
      (legacyBlocks (actorLeft swap) (safetyLeftInOrder safety))
      (legacyBlocks (actorRight swap) (safetyRightInOrder safety)))))
    atSite O19SiteRight = o19ActualRightLocatedBlock nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks
    atSite O19SiteLeft = o19ActualLeftLocatedBlock nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks
    atSite {n} (O19SiteBefore member) = o19ActualTargetBlock nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks n (legacySiteInTarget swap (O19SiteBefore member))
    atSite {n} (O19SiteAfter member) = o19ActualTargetBlock nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks n (legacySiteInTarget swap (O19SiteAfter member))

||| Construct the joint restricted result from source data only. This is
||| not the unrestricted attached-grammar producer and not an equality
||| with the selector in the opaque older decomposition.
export
0 sourceLegacyCursorLayout :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {initial, sourceFinal : SystemState name key value world error} -> (source : Transitions initial sourceFinal) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (syntax : (actor : name) -> (member : Elem actor sourceOrder) ->
    legacyBodySyntax (blockActorOnly (decomposedBlock blocks actor member)) = True) ->
  LegacyCursorLayoutResult name key world error value nameEq keyEq protocol swap source
    (cursorTrace (columnCursor (o19CartesianActualBlocks nameEq keyEq protocol swap source blocks premises safety unique
      ((\actor, member => legacyBodyFromSyntax (blockActorOnly (decomposedBlock blocks actor member)) (syntax actor member)) (actorLeft swap) (safetyLeftInOrder safety))
      ((\actor, member => legacyBodyFromSyntax (blockActorOnly (decomposedBlock blocks actor member)) (syntax actor member)) (actorRight swap) (safetyRightInOrder safety)))))
    (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))
    (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))
    (legacyChainCoordinates (cursorDerivation (columnCursor (o19CartesianActualBlocks nameEq keyEq protocol swap source blocks premises safety unique
      ((\actor, member => legacyBodyFromSyntax (blockActorOnly (decomposedBlock blocks actor member)) (syntax actor member)) (actorLeft swap) (safetyLeftInOrder safety))
      ((\actor, member => legacyBodyFromSyntax (blockActorOnly (decomposedBlock blocks actor member)) (syntax actor member)) (actorRight swap) (safetyRightInOrder safety))))))
sourceLegacyCursorLayout nameEq keyEq protocol swap source blocks premises safety unique syntax =
  legacyCursorLayoutResult nameEq keyEq protocol swap source blocks premises safety unique (\actor, member => legacyBodyFromSyntax (blockActorOnly (decomposedBlock blocks actor member)) (syntax actor member))
