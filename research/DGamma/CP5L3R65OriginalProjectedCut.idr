module DGamma.CP5L3R65OriginalProjectedCut

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R63OriginalRetainedRun
import DGamma.CP5L3R64MappedProjectedCut
import DGamma.CP5L3R64OriginMappedCut
import DGamma.CP5L3R65Capital
import DGamma.CP5L3R65Cursor
import DGamma.CP5L3R65FoldCommon
import DGamma.CP5L3R65InitialLedger
import DGamma.Metatheory
import Data.List
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce both defined projected runs from the actual aligned physical
||| originals, start the ledger at the real common empty registry, and
||| obtain all-name ordered rows and exact ambient at the original ends.
public export
0 l3r65OriginalProjectedCut :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) -> L3R65Capital inputs ->
  L3R64MappedProjectedCut (currentNameBijection (endpointRenaming inputs))
    (projectEffectState @{nameEq} endL) (projectEffectState @{nameEq} endR)
l3r65OriginalProjectedCut {nameEq} {keyEq} {initial} {tapeL} {tapeR} inputs cap =
  case l3r63OriginalRetainedRun nameEq keyEq tapeL (originalEmpty cap) (originalAlignedL cap) (originalIndependentL cap) of
    (wordL ** imageL ** (inventoryL, runsL, bridgeL)) =>
      case l3r63OriginalRetainedRun nameEq keyEq tapeR (originalEmpty cap) (originalAlignedR cap) (originalIndependentR cap) of
        (wordR ** imageR ** (inventoryR, runsR, bridgeR)) =>
          l3r65FoldCommon (length wordL) inputs cap inventoryL inventoryR
            (MkL3R65Cursor (projectEffectState @{nameEq} initial) (projectEffectState @{nameEq} initial)
              imageL imageR runsL runsR bridgeL bridgeR
              (l3r64OriginMappedCut nameEq (currentNameBijection (endpointRenaming inputs)) initial (originalEmpty cap))
              (l3r65InitialLedger (currentNameBijection (endpointRenaming inputs)))) reflexive
