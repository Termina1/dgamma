module DGamma.CP5L3R25OlderFinalCellAtCut

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionGenerationUnique
import DGamma.CP4DeletionWithdrawalCurrent
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.Metatheory
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Look backward from the final stamp, then reflect its exact source cell
||| at this aligned empty-origin prefix. A reinserted raw name cannot take
||| the role of the older birth at a later cut.
public export
0 l3r25OlderFinalCellAtCut :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, current, end : SystemState name key value world error} ->
  {site, last : Nat} -> {live, finalLive : GenerationEnvironment name} ->
  (prior : Transitions initial current) -> (rest : Transitions current end) ->
  AlignedTransitions name key world error value nameEq keyEq prior ->
  GenerationTraceScan nameEq Z [] prior site live ->
  GenerationTraceScan nameEq site live rest last finalLive ->
  (child : name) -> (stamp : RegistrationGeneration name) -> LT (generationBirthOrdinal stamp) site ->
  lookupCurrentGeneration @{nameEq} child finalLive = Just stamp ->
  (cell : Fiber name key value world error ** lookupFiber @{nameEq} child (registry current) = Just cell)
l3r25OlderFinalCellAtCut {name} {key} {world} {error} {value} {nameEq} {keyEq} {site} {last} {live} {finalLive}
  prior rest aligned scanned suffix child stamp earlier found =
    currentFiberFromEmptyScan name key world error value nameEq keyEq prior site live scanned aligned child stamp
      (currentGenerationAtScanStart nameEq child stamp site live
        (generationTraceScanPreservesUnique nameEq scanned UniqueNil)
        earlier rest last finalLive suffix found)
