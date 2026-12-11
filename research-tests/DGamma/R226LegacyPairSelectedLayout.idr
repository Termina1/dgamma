module DGamma.R226LegacyPairSelectedLayout

import DGamma.CP3
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianColumnsSpike
import DGamma.CP5O19ActualCartesianSpike
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.CP5O19ReachedBlocksSpike
import DGamma.CP5O19ReachedDecompositionSpike
import DGamma.CP5O19OperationalAssemblySpike
import DGamma.R222MacroAdjacentLayout
import DGamma.R222MacroOccurrence
import DGamma.R222MacroEndpoint
import DGamma.R224LegacyCoordinates
import DGamma.R225ActualLegacyLayout
import DGamma.R225ActualLegacySites
import DGamma.R226TwoWindowDecomposition
import DGamma.R226LegacyPairCursor
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| This layout is indexed by the NEW nominal selector's canonical projections,
||| not by another pair of cuts stored independently from that selector.
export
0 pairActualSelectedLayout :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {left, right : name} -> {initial, sourceLast : SystemState name key value world error} ->
  (source : Transitions initial sourceLast) ->
  (input : LegacyPairSource name key world error value nameEq keyEq protocol left right source) ->
  MacroAdjacentLayout name key world error value nameEq keyEq
    (decomposedBlock (pairSourceBlocks input) left (safetyLeftInOrder (pairSourceSafety input)))
    (decomposedBlock (pairSourceBlocks input) right (safetyRightInOrder (pairSourceSafety input)))
    (decomposedBlock (pairActualNominal nameEq keyEq protocol source input) right Here)
    (decomposedBlock (pairActualNominal nameEq keyEq protocol source input) left (There Here))
    (legacyChainCoordinates (cursorDerivation (pairActualCursor nameEq keyEq protocol source input)))
pairActualSelectedLayout nameEq keyEq protocol {left} {right} source input =
  legacyActualCursorLayout nameEq keyEq protocol (swapOnlyPair left right (pairDistinct input)) source
    (pairSourceBlocks input) (pairSourcePremises input) (pairSourceSafety input) (pairSourceUnique input)
    (pairLegacyBodies nameEq keyEq protocol source input)
