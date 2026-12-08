module DGamma.L2R30ReleaseBraid

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.CP4DeletionCommuteCore
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.L2R5Extensional
import DGamma.L2R29ChildSquare
import DGamma.L2R30LeafFrames
import DGamma.L2R30OwnedSquare
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30ReleaseReplay
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| One actual adjacent exchange and its frame. The first path is A,B,tail;
||| the second starts B,A at the same state and continues at the new cut.
||| The local and final ordered snapshots are distinct fields.
public export
data ReleaseCrossing : {name, key, world, error : Type} -> {value : key -> Type} ->
  DecEq name -> {start, leftEnd, rightEnd : SystemState name key value world error} ->
  Transitions start leftEnd -> Transitions start rightEnd -> Type where
  ReleasesCross : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {start, leftMid, leftCut, leftEnd, rightMid, rightCut, rightEnd : SystemState name key value world error} ->
    (a, b : name) -> (0 apart : Not (b = a)) ->
    (oldA : Transition start leftMid) -> (oldB : Transition leftMid leftCut) -> (oldSuffix : Transitions leftCut leftEnd) ->
    (newB : Transition start rightMid) -> (newA : Transition rightMid rightCut) -> (newSuffix : Transitions rightCut rightEnd) ->
    (0 oldALabel : transitionAction oldA = ORemove a) -> (0 oldBLabel : transitionAction oldB = ORemove b) ->
    (0 newBLabel : transitionAction newB = ORemove b) -> (0 newALabel : transitionAction newA = ORemove a) ->
    (0 localExternal : SameExternalOrchestration ne (MoreTransitions oldA (MoreTransitions oldB NoTransitions))
      (MoreTransitions newB (MoreTransitions newA NoTransitions))) ->
    (0 localSnapshot : runtimeSnapshot leftCut = runtimeSnapshot rightCut) ->
    (0 tailExternal : SameExternalOrchestration ne oldSuffix newSuffix) ->
    (0 outputSnapshot : runtimeSnapshot leftEnd = runtimeSnapshot rightEnd) ->
    ReleaseCrossing {name} {key} {world} {error} {value} ne
      (MoreTransitions oldA (MoreTransitions oldB oldSuffix)) (MoreTransitions newB (MoreTransitions newA newSuffix))
