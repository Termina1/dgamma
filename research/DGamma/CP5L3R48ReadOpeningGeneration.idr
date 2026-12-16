module DGamma.CP5L3R48ReadOpeningGeneration

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R27SplitGenerationScan
import DGamma.CP5L3R48OpeningGeneration
import DGamma.CP5L3R48OpeningSeed
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Split the real empty-origin scan at the last Begin. Its observed
||| source row forces an actual current stamp and an own earlier birth.
public export
0 l3r48ReadOpeningGeneration :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {initial, finalState : SystemState name key value world error} ->
  {tape : Transitions initial finalState} -> {endSite : Nat} -> {endLive : GenerationEnvironment name} ->
  (opening : LastOpeningResult name key world error value nameEq keyEq actor tape) ->
  bindings (registry initial) = [] ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  GenerationTraceScan nameEq Z [] tape endSite endLive ->
  L3R48OpeningGeneration nameEq keyEq actor opening endSite endLive
l3r48ReadOpeningGeneration {name} {key} {world} {error} {value} {nameEq} {keyEq} {actor} {endSite} {endLive}
    opening@(MkLastOpeningResult before opened prior begin later split _) empty aligned scan =
  case l3r27SplitGenerationScan prior (MoreTransitions (beginTransition begin) later)
    (replace {p = \segment => GenerationTraceScan nameEq Z [] segment endSite endLive} (sym split) scan) of
    (site ** live ** (_, scanPrior, GenerationTraceScanStep _ _ scanLater)) =>
      case alignedAppendSplit prior (MoreTransitions (beginTransition begin) later)
        (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym split) aligned) of
        (alignedPrior, _) => case l3r48OpeningSeed nameEq keyEq actor before opened begin of
          (component ** parent ** table ** _ ** (source, _, _)) =>
            case currentDomainFromEmptyScan name key world error value nameEq keyEq prior site live scanPrior alignedPrior empty
              actor (MkFiber component parent False table (Inactive Nothing)) source of
              (stamp ** readback) => MkL3R48OpeningGeneration site live stamp scanPrior scanLater readback
                (currentBirthFromGenerationScan name key world error value nameEq prior site live scanPrior actor stamp readback)
