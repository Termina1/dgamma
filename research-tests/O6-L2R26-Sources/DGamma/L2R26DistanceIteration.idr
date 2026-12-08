module DGamma.L2R26DistanceIteration

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.L2R5Extensional
import DGamma.L2R5ExtensionalRetire
import DGamma.L2R5RootCatalog
import DGamma.L2R6Phase
import DGamma.L2R18NativePassage
import DGamma.L2R20RetireNormalize
import DGamma.L2R20RetireScans
import DGamma.L2R22ArbitraryGroup
import DGamma.L2R23TwoDelay
import DGamma.L2R25StableSchedule
import DGamma.L2R25StableMotion
import DGamma.L2R6Iteration
import DGamma.L2R6Anchors
import DGamma.L2R23GroupPassage
import DGamma.L2R24CursorCuts
import DGamma.L2R25StablePhase
import DGamma.L2R25StableMeasure
import DGamma.L2R26OwnedMotion
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Convert exact physical framing equations into transport of the two
||| source-owned cut frames, without touching registry or edge witnesses.
export
0 alignOwnedRetirePair : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} ->
  {initial, leftEnd, rightEnd : SystemState name key value world error} ->
  {left, alignedLeft : Transitions initial leftEnd} -> {right, alignedRight : Transitions initial rightEnd} ->
  (0 oldExact : left = alignedLeft) -> (0 newExact : right = alignedRight) ->
  OwnedRetirePair name key world error value ne ke owner left right ->
  OwnedRetirePair name key world error value ne ke owner alignedLeft alignedRight
alignOwnedRetirePair Refl Refl cuts = cuts
