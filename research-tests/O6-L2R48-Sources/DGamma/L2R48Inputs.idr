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
import DGamma.L2R30LeafFrames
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
import DGamma.L2R39ParentStem
import DGamma.L2R45Source
import DGamma.L2R45Call
import DGamma.L2R45CallFacts
import DGamma.L2R45Survivor
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.CP5ConfluenceDeletionChainSpike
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

||| The literal shared prefix matches itself. Each physical ORemove in
||| the two ready routes is internal by its actual ChildOf source cell;
||| the ordered root spines match by the same component payloads.
export
0 literalAtReadyRoutes : {leftCut, rightCut : SystemState Nat Bool (\key => Unit) Unit String} ->
  (old : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \key => Unit}
    (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (siblingState 10))
    [1,2] [(4, anchorComponent True), (5, anchorComponent False)] leftCut) ->
  (new : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \key => Unit}
    (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (siblingState 10))
    [2,1] [(4, anchorComponent True), (5, anchorComponent False)] rightCut) ->
  (0 readyNew : LeafRoster {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \key => Unit}
    (fst fixtureDictionaries) 0 (registry (siblingState 10)) [2,1]) ->
  SameExternalOrchestration (fst fixtureDictionaries)
    (appendTransitions siblingPrefix (releaseRouteTrace old))
    (appendTransitions siblingPrefix (releaseRouteTrace new))
literalAtReadyRoutes old new readyNew = sameExternalAppendSpike (fst fixtureDictionaries)
  (sameExternalOrchestrationReflexiveSpike (fst fixtureDictionaries) siblingPrefix)
  (readyReleaseInputsMatch (fst fixtureDictionaries) (snd fixtureDictionaries) 0 ()
    (registry (siblingState 10)) old new siblingReadyRoster readyNew)

||| Read the checked roster of the same native return that owns the
||| [2,1] reindexing. No comparison to an older BA trace is needed.
export
0 returnedReadyRoster : LeafRoster {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \key => Unit}
  (fst fixtureDictionaries) 0 (registry (siblingState 10)) [2,1]
returnedReadyRoster = restoreOrder siblingReturned siblingReturnedWord
  where
    0 restoreOrder : (result : CanonicalReleaseReturn siblingReadySource) ->
      (0 found : canonicalWord siblingReadySource result = [2,1]) ->
      LeafRoster {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \key => Unit}
        (fst fixtureDictionaries) 0 (registry (siblingState 10)) [2,1]
    restoreOrder (_ ** normalized) found = replace
      {p = LeafRoster {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \key => Unit}
        (fst fixtureDictionaries) 0 (registry (siblingState 10))}
      found (reorderedRoster (nativeReturn normalized))

||| Literal inputs on the two independently reached release paths.
||| The right index is the projection of R45's native R44 return.
export
0 actualBaseExternal : SameExternalOrchestration (fst fixtureDictionaries)
  (appendTransitions siblingPrefix (releaseRouteTrace siblingOriginalRoute))
  (appendTransitions siblingPrefix (releaseRouteTrace siblingBARoute))
actualBaseExternal = literalAtReadyRoutes siblingOriginalRoute siblingBARoute returnedReadyRoster
