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

||| A finite path over actual traces. Each recursive neighbor is the
||| *literal same trace*, at the same indexed endpoint. Under does not
||| contribute a crossing: it keeps one native common sharedEdge edge.
public export
data ReleaseBraid : {name, key, world, error : Type} -> {value : key -> Type} ->
  DecEq name -> Nat -> {start, leftEnd, rightEnd : SystemState name key value world error} ->
  Transitions start leftEnd -> Transitions start rightEnd -> Type where
  BraidStop : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {start, end : SystemState name key value world error} -> (run : Transitions start end) ->
    ReleaseBraid {name} {key} {world} {error} {value} ne 0 run run
  BraidHop : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {start, leftEnd, midEnd, rightEnd : SystemState name key value world error} ->
    {left : Transitions start leftEnd} -> {middle : Transitions start midEnd} -> {right : Transitions start rightEnd} -> {hops : Nat} ->
    ReleaseCrossing {name} {key} {world} {error} {value} ne left middle ->
    ReleaseBraid {name} {key} {world} {error} {value} ne hops middle right ->
    ReleaseBraid {name} {key} {world} {error} {value} ne (S hops) left right
  BraidUnder : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {start, cut, leftEnd, rightEnd : SystemState name key value world error} ->
    {left : Transitions cut leftEnd} -> {right : Transitions cut rightEnd} -> {hops : Nat} ->
    (sharedEdge : Transition start cut) -> ReleaseBraid {name} {key} {world} {error} {value} ne hops left right ->
    ReleaseBraid {name} {key} {world} {error} {value} ne hops (MoreTransitions sharedEdge left) (MoreTransitions sharedEdge right)

||| Project the exact snapshots across a real chain of neighbors.
export
0 braidSnapshot : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {hops : Nat} -> {start, leftEnd, rightEnd : SystemState name key value world error} ->
  {left : Transitions start leftEnd} -> {right : Transitions start rightEnd} ->
  ReleaseBraid {name} {key} {world} {error} {value} ne hops left right -> runtimeSnapshot leftEnd = runtimeSnapshot rightEnd
braidSnapshot (BraidStop _) = Refl
braidSnapshot {ne} (BraidHop crossing rest) = trans (observed crossing) (braidSnapshot rest)
  where
    0 observed : {cut : SystemState name key value world error} ->
      {sourceRun : Transitions start leftEnd} -> {nextRun : Transitions start cut} ->
      ReleaseCrossing {name} {key} {world} {error} {value} ne sourceRun nextRun ->
      runtimeSnapshot leftEnd = runtimeSnapshot cut
    observed (ReleasesCross _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ output) = output
braidSnapshot (BraidUnder _ rest) = braidSnapshot rest

||| Frozen external order across the path, including any shared prefix.
export
0 braidExternal : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {hops : Nat} -> {start, leftEnd, rightEnd : SystemState name key value world error} ->
  {left : Transitions start leftEnd} -> {right : Transitions start rightEnd} ->
  ReleaseBraid {name} {key} {world} {error} {value} ne hops left right -> SameExternalOrchestration ne left right
braidExternal ne (BraidStop run) = sameExternalOrchestrationReflexiveSpike ne run
braidExternal ne (BraidHop crossing rest) = sameExternalOrchestrationTransitiveSpike ne (observed crossing) (braidExternal ne rest)
  where
    0 observed : {cut : SystemState name key value world error} ->
      {sourceRun : Transitions start leftEnd} -> {nextRun : Transitions start cut} ->
      ReleaseCrossing {name} {key} {world} {error} {value} ne sourceRun nextRun -> SameExternalOrchestration ne sourceRun nextRun
    observed (ReleasesCross _ _ _ _ _ _ _ _ _ _ _ _ _ local _ wrapped _) = sameExternalAppendSpike ne local wrapped
braidExternal ne (BraidUnder sharedEdge rest) = sameExternalAppendSpike ne
  (sameExternalOrchestrationReflexiveSpike ne (MoreTransitions sharedEdge NoTransitions)) (braidExternal ne rest)

||| The local endpoint equation used by the suffix replay. No native check
||| is normalized here, only ordered deletion algebra.
export
0 exchangedDeletionCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ambient : world) -> (source : Registry name key value world error) ->
  (a, b : name) -> (0 apart : Not (b = a)) ->
  runtimeSnapshot {name} {key} {world} {error} {value}
    (MkSystemState ambient (deleteBinding @{ne} b (deleteBinding @{ne} a source))) =
  runtimeSnapshot {name} {key} {world} {error} {value}
    (MkSystemState ambient (deleteBinding @{ne} a (deleteBinding @{ne} b source)))
exchangedDeletionCut ne ambient source a b apart =
  cong (MkRuntimeSnapshot ambient) (deleteBindingDistinctCommuteBindings ne b a apart source)
