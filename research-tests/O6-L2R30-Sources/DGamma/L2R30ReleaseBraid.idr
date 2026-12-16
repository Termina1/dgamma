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
import DGamma.L2R10PhaseScan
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

||| Cross the actual first pair and replay every later edge at the new
||| reached cursor. Checks are the producer-owned S9 result. The next
||| recursive call can keep the *same* first B and operate on its real tail.
export
0 frameSiblingCrossing : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner : name) -> (ambient : world) -> (source : Registry name key value world error) ->
  (a, b : name) -> (0 apart : Not (b = a)) ->
  {children : List name} -> {roots : List (name, Component key value world error)} -> {final : SystemState name key value world error} ->
  (aReady : ReadyLeaf name key world error value ne owner a source) ->
  (bReady : ReadyLeaf name key world error value ne owner b source) ->
  (restReady : LeafRoster {name} {key} {world} {error} {value} ne owner source children) ->
  (0 omitA : Not (Elem a children)) -> (0 omitB : Not (Elem b children)) ->
  (0 oldA : checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke}
    (ORemove a) (MkSystemState ambient source) = Just (ORemoveTag, MkSystemState ambient (deleteBinding @{ne} a source))) ->
  (0 oldB : checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke}
    (ORemove b) (MkSystemState ambient (deleteBinding @{ne} a source)) =
    Just (ORemoveTag, MkSystemState ambient (deleteBinding @{ne} b (deleteBinding @{ne} a source)))) ->
  (tail : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient
    (deleteBinding @{ne} b (deleteBinding @{ne} a source)) children roots final) ->
  (checks : SiblingChecks name key world error value ne ke ambient source a b) ->
  (destination : SystemState name key value world error **
    afterFirst : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient (deleteBinding @{ne} b source) (a :: children) roots destination **
    ReleaseCrossing {name} {key} {world} {error} {value} ne {start = MkSystemState ambient source} {leftEnd = final} {rightEnd = destination}
      (releaseRouteTrace {name} {key} {world} {error} {value} {ne} {ke} {ambient} {source}
        (ReleaseStep {source} a oldA (ReleaseStep {source = deleteBinding @{ne} a source} b oldB tail)))
      (releaseRouteTrace {name} {key} {world} {error} {value} {ne} {ke} {ambient} {source}
        (ReleaseStep {source} b (checkedEarlyB checks) afterFirst)))
frameSiblingCrossing {name} {key} {world} {error} {value} ne ke owner ambient source a b apart aReady bReady restReady omitA omitB oldA oldB tail checks =
  case replayReleaseRoute ne ke owner ambient (deleteBinding @{ne} b (deleteBinding @{ne} a source)) (deleteBinding @{ne} a (deleteBinding @{ne} b source)) tail
    (rosterAfterDelete ne owner b (deleteBinding @{ne} a source) omitB (rosterAfterDelete ne owner a source omitA restReady))
    (rosterAfterDelete ne owner a (deleteBinding @{ne} b source) omitA (rosterAfterDelete ne owner b source omitB restReady))
    localSnapshot
    (checkedActionTargetValid ne ke (ORemove a) (MkSystemState ambient (deleteBinding @{ne} b source))
      (MkSystemState ambient (deleteBinding @{ne} a (deleteBinding @{ne} b source))) ORemoveTag (checkedLateA checks)) of
    (destination ** replay ** (external, output)) =>
      (destination ** ReleaseStep a (checkedLateA checks) replay **
        ReleasesCross a b apart (Fired ne ke (ORemove a) ORemoveTag oldA) (Fired ne ke (ORemove b) ORemoveTag oldB) (releaseRouteTrace tail)
          (Fired ne ke (ORemove b) ORemoveTag (checkedEarlyB checks)) (Fired ne ke (ORemove a) ORemoveTag (checkedLateA checks)) (releaseRouteTrace replay)
          Refl Refl Refl Refl (internalPairsExternal ne owner
            (Fired ne ke (ORemove a) ORemoveTag oldA) (Fired ne ke (ORemove b) ORemoveTag oldB)
            (Fired ne ke (ORemove b) ORemoveTag (checkedEarlyB checks)) (Fired ne ke (ORemove a) ORemoveTag (checkedLateA checks))
            (readyOwner ne ambient source owner a aReady)
            (readyOwner ne ambient (deleteBinding @{ne} a source) owner b (readyLeafAfterDelete ne owner b a source apart bReady))
            (readyOwner ne ambient source owner b bReady)
            (readyOwner ne ambient (deleteBinding @{ne} b source) owner a (readyLeafAfterDelete ne owner a b source (\eq => apart (sym eq)) aReady)))
          localSnapshot external output)
  where
    0 localSnapshot : runtimeSnapshot {name} {key} {world} {error} {value}
      (MkSystemState ambient (deleteBinding @{ne} b (deleteBinding @{ne} a source))) =
      runtimeSnapshot {name} {key} {world} {error} {value}
        (MkSystemState ambient (deleteBinding @{ne} a (deleteBinding @{ne} b source)))
    localSnapshot = exchangedDeletionCut ne ambient source a b apart

||| Bubble A over exactly one native sibling at a time. At each recursive
||| call the shared first B is the actual produced edge and both neighbors
||| use its literal target. The remaining input is the freshly replayed
||| path, not the pre-swap tail or a desired output trace supplied by caller.
export
0 deferRelease : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner : name) -> (ambient : world) -> (source : Registry name key value world error) ->
  (a : name) -> (siblings : List name) -> {roots : List (name, Component key value world error)} ->
  {final : SystemState name key value world error} ->
  (original : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source (a :: siblings) roots final) ->
  ReadyLeaf name key world error value ne owner a source -> LeafRoster {name} {key} {world} {error} {value} ne owner source siblings ->
  (0 uniqueA : Not (Elem a siblings)) ->
  (0 valid : registryWellFormed {name} {key} {world} {error} {value} @{ne} @{ke} (MkSystemState ambient source) = True) ->
  (destination : SystemState name key value world error **
    reordered : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source (siblings ++ [a]) roots destination **
    ReleaseBraid {name} {key} {world} {error} {value} ne (length siblings) {start = MkSystemState ambient source}
      (releaseRouteTrace original) (releaseRouteTrace reordered))
deferRelease ne ke owner ambient source a [] orig aReady roster uniqueA valid = (_ ** orig ** BraidStop (releaseRouteTrace orig))
deferRelease {name} {key} {world} {error} {value} ne ke owner ambient source a (b :: siblings) orig aReady roster uniqueA valid =
  case roster of
    LeafRosterMore bReady uniqueB tailReady =>
      case orig of
        ReleaseStep _ oldA rest =>
          case rest of
            ReleaseStep _ oldB tail =>
              next aReady bReady tailReady uniqueB oldA oldB tail
  where
    0 apart : Not (b = a)
    apart eq = uniqueA (replace {p = \n => Elem n (b :: siblings)} eq Here)
    0 next : (aLeaf : ReadyLeaf name key world error value ne owner a source) ->
      (bLeaf : ReadyLeaf name key world error value ne owner b source) ->
      (remaining : LeafRoster {name} {key} {world} {error} {value} ne owner source siblings) ->
      (0 uniqueB : Not (Elem b siblings)) ->
      (0 first : checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke}
        (ORemove a) (MkSystemState ambient source) = Just (ORemoveTag, MkSystemState ambient (deleteBinding @{ne} a source))) ->
      (0 second : checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke}
        (ORemove b) (MkSystemState ambient (deleteBinding @{ne} a source)) =
        Just (ORemoveTag, MkSystemState ambient (deleteBinding @{ne} b (deleteBinding @{ne} a source)))) ->
      (suffix : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient
        (deleteBinding @{ne} b (deleteBinding @{ne} a source)) siblings roots final) ->
      (destination : SystemState name key value world error **
        reordered : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source (b :: (siblings ++ [a])) roots destination **
        ReleaseBraid {name} {key} {world} {error} {value} ne (S (length siblings)) {start = MkSystemState ambient source}
          (releaseRouteTrace {ne} {ke} {ambient} {source} (ReleaseStep {source} a first
            (ReleaseStep {source = deleteBinding @{ne} a source} b second suffix))) (releaseRouteTrace reordered))
    next aLeaf bLeaf remaining uniqueB first second suffix =
      case frameSiblingCrossing ne ke owner ambient source a b apart aLeaf bLeaf remaining
        (\seen => uniqueA (There seen)) uniqueB first second suffix checks of
        (middle ** shifted ** crossing) =>
          case deferRelease ne ke owner ambient (deleteBinding @{ne} b source) a siblings shifted
            (readyLeafAfterDelete ne owner a b source (\eq => apart (sym eq)) aLeaf)
            (rosterAfterDelete ne owner b source uniqueB remaining) (\seen => uniqueA (There seen))
            (checkedActionTargetValid ne ke (ORemove b) (MkSystemState ambient source)
              (MkSystemState ambient (deleteBinding @{ne} b source)) ORemoveTag (checkedEarlyB checks)) of
            (destination ** reordered ** path) =>
              (destination ** ReleaseStep b (checkedEarlyB checks) reordered **
                BraidHop crossing (BraidUnder (Fired ne ke (ORemove b) ORemoveTag (checkedEarlyB checks)) path))
      where
        checks : SiblingChecks name key world error value ne ke ambient source a b
        checks = siblingChecks ne ke ambient source owner a b apart aLeaf bLeaf valid second

||| Keep the real already executed prefix on both sides of each hop.
export
0 braidWithNativePrefix : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {hops : Nat} -> {initial, start, leftEnd, rightEnd : SystemState name key value world error} ->
  (pre : Transitions initial start) -> {left : Transitions start leftEnd} -> {right : Transitions start rightEnd} ->
  ReleaseBraid {name} {key} {world} {error} {value} ne hops left right ->
  ReleaseBraid {name} {key} {world} {error} {value} ne hops (appendTransitions pre left) (appendTransitions pre right)
braidWithNativePrefix NoTransitions path = path
braidWithNativePrefix (MoreTransitions edge rest) path = BraidUnder edge (braidWithNativePrefix rest path)
