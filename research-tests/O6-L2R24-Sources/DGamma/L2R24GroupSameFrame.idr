module DGamma.L2R24GroupSameFrame

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5Extensional
import DGamma.L2R6ForcedScan
import DGamma.L2R18NativePassage
import DGamma.L2R20RetireNormalize
import DGamma.L2R20RetireScans
import DGamma.L2R20RetireSpine
import DGamma.L2R20RetireSquare
import DGamma.L2R22ArbitraryGroup
import DGamma.L2R23GroupPassage
import DGamma.L2R23TailReplay
import DGamma.L2R23TwoDelay
import DGamma.L2R5RootCatalog
import DGamma.L2R6Phase
import DGamma.L2R8NativeWords
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| The native passage, external order, actual phases and endpoint on ONE
||| frame constructed as history ++ (seed :: past). Unlike N19 alone, the
||| input cannot independently choose a prefix/index for the first two.
public export
record GroupMoveOnReleaseFrame (name, key, world, error : Type) (value : key -> Type)
  (ne : DecEq name) (ke : DecEq key) (root, seed, owner : name)
  (comp, seedComp : Component key value world error) (n : Nat)
  {initial, boundary, afterSeed, cut, oldCut, oldBorn, oldEnd : SystemState name key value world error}
  {history : Transitions initial boundary} {previous : Transitions afterSeed cut}
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history)
  (0 seedCheck : checkedApplyAction @{ne} @{ke} (OInsert seed Root seedComp) boundary = Just (OInsertTag, afterSeed))
  (past : RetireSpine ne ke root owner n previous)
  (0 skip : (bound : Nat) -> scanReleaseOrdinals ne ke comp 0 bound base = [])
  (crossed : ForeignRetire name key world error value ne ke root owner cut oldCut)
  (0 oldCheck : checkedApplyAction @{ne} @{ke} (OInsert root Root comp) oldCut = Just (OInsertTag, oldBorn))
  (post : Transitions oldBorn oldEnd) where
  constructor MkGroupMoveOnReleaseFrame
  frameHop : GroupPassageResult name key world error value ne ke root owner comp base
    (appendTransitions history (MoreTransitions (Fired ne ke (OInsert seed Root seedComp) OInsertTag seedCheck) previous)) crossed oldCheck post
  0 framePassageAndExternal : (NativeRootPassage name key world error value
      (appendTransitions history (MoreTransitions (Fired ne ke (OInsert seed Root seedComp) OInsertTag seedCheck)
        (appendTransitions previous (MoreTransitions (foreignRetireEdge crossed)
          (MoreTransitions (Fired ne ke (OInsert root Root comp) OInsertTag oldCheck) post)))))
      (appendTransitions history (MoreTransitions (Fired ne ke (OInsert seed Root seedComp) OInsertTag seedCheck)
        (appendTransitions previous (MoreTransitions (Fired ne ke (OInsert root Root comp) OInsertTag (swappedRootCheck (movedPair frameHop)))
          (MoreTransitions (foreignRetireEdge (swappedRetire (movedPair frameHop))) (copiedGroupTrace (movedContinuation frameHop))))))),
    SameExternalOrchestration ne
      (appendTransitions history (MoreTransitions (Fired ne ke (OInsert seed Root seedComp) OInsertTag seedCheck)
        (appendTransitions previous (MoreTransitions (foreignRetireEdge crossed)
          (MoreTransitions (Fired ne ke (OInsert root Root comp) OInsertTag oldCheck) post)))))
      (appendTransitions history (MoreTransitions (Fired ne ke (OInsert seed Root seedComp) OInsertTag seedCheck)
        (appendTransitions previous (MoreTransitions (Fired ne ke (OInsert root Root comp) OInsertTag (swappedRootCheck (movedPair frameHop)))
          (MoreTransitions (foreignRetireEdge (swappedRetire (movedPair frameHop))) (copiedGroupTrace (movedContinuation frameHop))))))))
  0 framePhases : RetireSchedulePhaseFamily ne ke (orderedWholeTrail {nameEq = ne} {keyEq = ke} {seed} {firstComp = seedComp}
    base seedCheck (reachedGroupMoveTail past skip frameHop))
  0 frameEndpoint : RegistryExtensional name key world error value ne oldEnd (copiedGroupEnd (movedContinuation frameHop))

||| Produce the common frame, not an equation identifying independently
||| supplied prefixes. Only associativity of actual checked append is used.
export
0 passAndPhaseSameFrame : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (root, seed, owner : name) -> (comp, seedComp : Component key value world error) -> {n : Nat} ->
  {initial, boundary, afterSeed, cut, oldCut, oldBorn, oldEnd : SystemState name key value world error} ->
  {history : Transitions initial boundary} -> {previous : Transitions afterSeed cut} -> {post : Transitions oldBorn oldEnd} ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history) ->
  (ready : ReleaseCompletePrefix name key world error value ne ke owner seedComp base) ->
  (0 seedCheck : checkedApplyAction @{ne} @{ke} (OInsert seed Root seedComp) boundary = Just (OInsertTag, afterSeed)) ->
  (past : RetireSpine ne ke root owner n previous) ->
  (0 skip : (bound : Nat) -> scanReleaseOrdinals ne ke comp 0 bound base = []) ->
  (crossed : ForeignRetire name key world error value ne ke root owner cut oldCut) ->
  (0 oldCheck : checkedApplyAction @{ne} @{ke} (OInsert root Root comp) oldCut = Just (OInsertTag, oldBorn)) ->
  (later : OrderedGroupTail ne ke owner base post) ->
  GroupMoveOnReleaseFrame name key world error value ne ke root seed owner comp seedComp n base seedCheck past skip crossed oldCheck post
passAndPhaseSameFrame {name} {key} {world} {error} {value} ne ke root seed owner comp seedComp {n} {boundary} {afterSeed} {cut} {oldEnd}
  {history} {previous} {post} base ready seedCheck past skip crossed oldCheck later =
  finish (passWithLaterBirths ne ke root owner comp base (appendTransitions history portion) crossed oldCheck later)
  where
    0 portion : Transitions boundary cut
    portion = MoreTransitions (Fired ne ke (OInsert seed Root seedComp) OInsertTag seedCheck) previous
    0 finish : (hop : GroupPassageResult name key world error value ne ke root owner comp base
      (appendTransitions history portion) crossed oldCheck post) ->
      GroupMoveOnReleaseFrame name key world error value ne ke root seed owner comp seedComp n base seedCheck past skip crossed oldCheck post
    finish hop = MkGroupMoveOnReleaseFrame hop
      (alignNativeMotion
        (appendTransitionsAssociative history portion (MoreTransitions (foreignRetireEdge crossed)
          (MoreTransitions (Fired ne ke (OInsert root Root comp) OInsertTag oldCheck) post)))
        (appendTransitionsAssociative history portion (MoreTransitions (Fired ne ke (OInsert root Root comp) OInsertTag (swappedRootCheck (movedPair hop)))
          (MoreTransitions (foreignRetireEdge (swappedRetire (movedPair hop))) (copiedGroupTrace (movedContinuation hop)))))
        (movedPassage hop, movedExternal hop))
      (\entry, member, forced => reachedGroupMovePhases {ne} {ke} {root} {seed} {owner} {comp} {seedComp}
        base ready seedCheck past skip hop entry member forced)
      (copiedGroupEndpoint (movedContinuation hop))
