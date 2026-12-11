module DGamma.L2R48Inputs

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import Data.Bool
import Data.Nat
import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R34Native
import DGamma.L2R34Release
import DGamma.L2R35LeafSuffix
import DGamma.L2R35LeafInputs
import DGamma.L2R35ObservedOpening
import DGamma.L2R35OriginalNeutralPair
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R42Normalize
import DGamma.L2R42NormalLaws
import DGamma.L2R44CanonicalRun
import DGamma.L2R45Source
import DGamma.L2R45Call
import DGamma.L2R45CallFacts
import DGamma.L2R45Survivor
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.L2R45Roots
import DGamma.L2R47Original

%default total
%unbound_implicits off

||| A pair of checked leaf lives contributes no external orchestration.
||| Preserve the independent trace indices and the physical append.
export
0 appendCheckedLifeInputs : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {0 actors : List name} ->
  {0 leftFirst, rightFirst, leftCut, rightCut, leftEnd, rightEnd : SystemState name key value world error} ->
  {left : Transitions leftFirst leftCut} -> {right : Transitions rightFirst rightCut} ->
  (0 before : SameExternalOrchestration ne left right) ->
  (ownLeft : EmptyLeafLife ne ke actors leftCut leftEnd) ->
  (ownRight : EmptyLeafLife ne ke actors rightCut rightEnd) ->
  SameExternalOrchestration ne
    (appendTransitions left (leafLifeTrace ne ke ownLeft))
    (appendTransitions right (leafLifeTrace ne ke ownRight))
appendCheckedLifeInputs ne ke before ownLeft ownRight =
  sameExternalAppendSpike ne before (leafInputsInternal ne ke ownLeft ownRight)
