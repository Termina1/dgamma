module DGamma.R227LegacyContextWindows

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianColumnsSpike
import DGamma.CP5O19ActualCartesianSpike
import DGamma.CP5O19ReachedBlocksSpike
import DGamma.CP5O19GridCertificationSpike
import DGamma.R227ContextSites
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The exact legacy Cartesian cursor on an arbitrary actor-order context.
public export
0 contextCursor :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {initial, sourceFinal : SystemState name key value world error} -> (source : Transitions initial sourceFinal) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (legacyBlocks : (actor : name) -> (member : Elem actor sourceOrder) ->
    LegacyActorOnly actor (blockBody (decomposedBlock blocks actor member))) ->
  O19ReachedCursor name key world error value protocol nameEq keyEq source
contextCursor nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks =
  columnCursor (o19CartesianActualBlocks nameEq keyEq protocol swap source blocks premises safety unique
    (legacyBlocks (actorLeft swap) (safetyLeftInOrder safety))
    (legacyBlocks (actorRight swap) (safetyRightInOrder safety)))

||| Reconstruct the original member at this exact surrounding position.
public export
0 contextSourceFrontMember :
  {name : Type} -> {sourceOrder, targetOrder : List name} ->
  (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) -> {actor : name} ->
  Elem actor (actorPrefix swap) -> Elem actor sourceOrder
contextSourceFrontMember {actor} swap member =
  replace {p = Elem actor} (sym (actorBeforeExact swap))
    (fst (o19ElemAppendInjections (actorPrefix swap) ((actorLeft swap) :: (actorRight swap) :: (actorSuffix swap))) member)

||| Reconstruct the original member at this exact surrounding position.
public export
0 contextSourceTailMember :
  {name : Type} -> {sourceOrder, targetOrder : List name} ->
  (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) -> {actor : name} ->
  Elem actor (actorSuffix swap) -> Elem actor sourceOrder
contextSourceTailMember {actor} swap member =
  replace {p = Elem actor} (sym (actorBeforeExact swap))
    (snd (o19ElemAppendInjections (actorPrefix swap) ((actorLeft swap) :: (actorRight swap) :: (actorSuffix swap))) (There (There member)))

||| The native ORIGINAL gap to the adjacent pair, derived from the exact list split.
public export
0 contextSourceFrontGap :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {initial, sourceFinal : SystemState name key value world error} -> (source : Transitions initial sourceFinal) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises) ->
  (actor : name) -> (member : Elem actor (actorPrefix swap)) ->
  BlockBefore name key world error value nameEq keyEq source actor (actorLeft swap)
    (decomposedBlock blocks actor (contextSourceFrontMember swap member)) (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))
contextSourceFrontGap nameEq keyEq protocol swap source blocks premises safety actor member =
  decomposedBlocksFollowOrder blocks actor (actorLeft swap)
    (contextSourceFrontMember swap member) (safetyLeftInOrder safety)
    (replace {p = BeforeIn actor (actorLeft swap)} (sym (actorBeforeExact swap))
      (o19BeforeAppendedSelected (actorPrefix swap) (actorLeft swap) ((actorRight swap) :: (actorSuffix swap)) member))

||| The native ORIGINAL gap to the adjacent pair, derived from the exact list split.
public export
0 contextSourceTailGap :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {initial, sourceFinal : SystemState name key value world error} -> (source : Transitions initial sourceFinal) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises) ->
  (actor : name) -> (member : Elem actor (actorSuffix swap)) ->
  BlockBefore name key world error value nameEq keyEq source (actorRight swap) actor
    (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)) (decomposedBlock blocks actor (contextSourceTailMember swap member))
contextSourceTailGap nameEq keyEq protocol swap source blocks premises safety actor member =
  decomposedBlocksFollowOrder blocks (actorRight swap) actor
    (safetyRightInOrder safety) (contextSourceTailMember swap member)
    (replace {p = BeforeIn (actorRight swap) actor} (sym (actorBeforeExact swap))
      (o19BeforeInPrepend (actorPrefix swap) (BeforeThere (BeforeHere member))))

||| Return the actual untouched reached window with its own start, width and end laws.
public export
0 contextFrontWindow :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {initial, sourceFinal : SystemState name key value world error} -> (source : Transitions initial sourceFinal) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (legacyBlocks : (actor : name) -> (member : Elem actor sourceOrder) ->
    LegacyActorOnly actor (blockBody (decomposedBlock blocks actor member))) ->
  (actor : name) -> (member : Elem actor (actorPrefix swap)) ->
  (window : LocatedOpenEpisodeBlock name key world error value nameEq keyEq actor (cursorTrace (contextCursor nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks)) **
    (transitionCount (traceBeforeBlock window) = transitionCount (traceBeforeBlock (decomposedBlock blocks actor (contextSourceFrontMember swap member))),
     (transitionCount (actorBlockTrace window) = transitionCount (actorBlockTrace (decomposedBlock blocks actor (contextSourceFrontMember swap member))),
      transitionCount (prefixThroughBlock window) = transitionCount (prefixThroughBlock (decomposedBlock blocks actor (contextSourceFrontMember swap member))))))
contextFrontWindow nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks actor member =
  (o19ActualUntouchedBeforeBlock nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks actor (decomposedBlock blocks actor (contextSourceFrontMember swap member))
      (legacyBlocks actor (contextSourceFrontMember swap member)) (contextSourceFrontGap nameEq keyEq protocol swap source blocks premises safety actor member) **
   o19ActualUntouchedBeforeCounts nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks actor (decomposedBlock blocks actor (contextSourceFrontMember swap member))
      (legacyBlocks actor (contextSourceFrontMember swap member)) (contextSourceFrontGap nameEq keyEq protocol swap source blocks premises safety actor member))

||| Return the actual untouched reached window with its own start, width and end laws.
public export
0 contextTailWindow :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {initial, sourceFinal : SystemState name key value world error} -> (source : Transitions initial sourceFinal) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (legacyBlocks : (actor : name) -> (member : Elem actor sourceOrder) ->
    LegacyActorOnly actor (blockBody (decomposedBlock blocks actor member))) ->
  (actor : name) -> (member : Elem actor (actorSuffix swap)) ->
  (window : LocatedOpenEpisodeBlock name key world error value nameEq keyEq actor (cursorTrace (contextCursor nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks)) **
    (transitionCount (traceBeforeBlock window) = transitionCount (traceBeforeBlock (decomposedBlock blocks actor (contextSourceTailMember swap member))),
     (transitionCount (actorBlockTrace window) = transitionCount (actorBlockTrace (decomposedBlock blocks actor (contextSourceTailMember swap member))),
      transitionCount (prefixThroughBlock window) = transitionCount (prefixThroughBlock (decomposedBlock blocks actor (contextSourceTailMember swap member))))))
contextTailWindow nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks actor member =
  (o19ActualUntouchedAfterBlock nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks actor (decomposedBlock blocks actor (contextSourceTailMember swap member))
      (legacyBlocks actor (contextSourceTailMember swap member)) (contextSourceTailGap nameEq keyEq protocol swap source blocks premises safety actor member) **
   o19ActualUntouchedAfterCounts nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks actor (decomposedBlock blocks actor (contextSourceTailMember swap member))
      (legacyBlocks actor (contextSourceTailMember swap member)) (contextSourceTailGap nameEq keyEq protocol swap source blocks premises safety actor member))

||| The selected windows are precisely the actual moved and reconstructed untouched windows.
public export
0 contextWindowAt :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {initial, sourceFinal : SystemState name key value world error} -> (source : Transitions initial sourceFinal) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (legacyBlocks : (actor : name) -> (member : Elem actor sourceOrder) ->
    LegacyActorOnly actor (blockBody (decomposedBlock blocks actor member))) ->
  {actor : name} -> O19SwapSite (actorPrefix swap) (actorLeft swap) (actorRight swap) (actorSuffix swap) actor ->
  LocatedOpenEpisodeBlock name key world error value nameEq keyEq actor (cursorTrace (contextCursor nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks))
contextWindowAt nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks selected =
  contextWindowForSite {window = \actor => LocatedOpenEpisodeBlock name key world error value nameEq keyEq actor (cursorTrace (contextCursor nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks))}
    (\actor, member => (fst (contextFrontWindow nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks actor member))) (o19ActualRightLocatedBlock nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks) (o19ActualLeftLocatedBlock nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks)
    (\actor, member => (fst (contextTailWindow nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks actor member))) selected

||| Transport only the scalar bounds on the selected native ranges.
export
0 contextRewriteBounds :
  {newEnd, oldEnd, newStart, oldStart : Nat} ->
  newEnd = oldEnd -> newStart = oldStart -> LTE oldEnd oldStart -> LTE newEnd newStart
contextRewriteBounds Refl Refl ordered = ordered

||| Compose real physical order through an intermediate window on the same trace.
export
0 contextJoinBlockOrder :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {early, middleActor, late : name} ->
  {first, finalState : SystemState name key value world error} -> (trace : Transitions first finalState) ->
  (a : LocatedOpenEpisodeBlock name key world error value nameEq keyEq early trace) ->
  (b : LocatedOpenEpisodeBlock name key world error value nameEq keyEq middleActor trace) ->
  (c : LocatedOpenEpisodeBlock name key world error value nameEq keyEq late trace) ->
  BlockBefore name key world error value nameEq keyEq trace early middleActor
    a b ->
  BlockBefore name key world error value nameEq keyEq trace middleActor late
    b c ->
  BlockBefore name key world error value nameEq keyEq trace early late
    a c
contextJoinBlockOrder trace a b c ab bc =
  o19BlockBeforeByCount trace a c
    (transitive (o19OrderedBoundaryLTE trace a b ab)
      (transitive (replace {p = LTE (transitionCount (traceBeforeBlock b))}
        (sym (o19PrefixThroughCount b)) (lteAddRight (transitionCount (traceBeforeBlock b))))
        (o19OrderedBoundaryLTE trace b c bc)))

||| The original same-band gap transports through independently proved native boundary laws.
export
0 contextFrontOrder :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {initial, sourceFinal : SystemState name key value world error} -> (source : Transitions initial sourceFinal) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (legacyBlocks : (actor : name) -> (member : Elem actor sourceOrder) ->
    LegacyActorOnly actor (blockBody (decomposedBlock blocks actor member))) ->
  (early, late : name) -> (first : Elem early (actorPrefix swap)) -> (last : Elem late (actorPrefix swap)) ->
  BeforeIn early late ((actorPrefix swap) ++ ((actorRight swap) :: (actorLeft swap) :: (actorSuffix swap))) ->
  BlockBefore name key world error value nameEq keyEq (cursorTrace (contextCursor nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks)) early late
    (fst (contextFrontWindow nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks early first)) (fst (contextFrontWindow nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks late last))
contextFrontOrder nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks early late first last ordered =
  o19BlockBeforeByCount (cursorTrace (contextCursor nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks))
    (fst (contextFrontWindow nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks early first))
    (fst (contextFrontWindow nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks late last))
    (contextRewriteBounds (snd (snd (snd (contextFrontWindow nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks early first))))
      (fst (snd (contextFrontWindow nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks late last)))
      (o19OrderedBoundaryLTE source (decomposedBlock blocks early (contextSourceFrontMember swap first)) (decomposedBlock blocks late (contextSourceFrontMember swap last))
        (decomposedBlocksFollowOrder blocks early late (contextSourceFrontMember swap first)
          (contextSourceFrontMember swap last)
            (replace {p = BeforeIn early late} (sym (actorBeforeExact swap))
              (o19BeforeChangeSuffix (actorPrefix swap) ((actorRight swap) :: (actorLeft swap) :: (actorSuffix swap)) ((actorLeft swap) :: (actorRight swap) :: (actorSuffix swap))
                (replace {p = UniqueKeys} (actorAfterExact swap) (o19ActualTargetUnique nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks)) last ordered)))))

||| The original same-band gap transports through independently proved native boundary laws.
export
0 contextTailOrder :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {initial, sourceFinal : SystemState name key value world error} -> (source : Transitions initial sourceFinal) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (legacyBlocks : (actor : name) -> (member : Elem actor sourceOrder) ->
    LegacyActorOnly actor (blockBody (decomposedBlock blocks actor member))) ->
  (early, late : name) -> (first : Elem early (actorSuffix swap)) -> (last : Elem late (actorSuffix swap)) ->
  BeforeIn early late ((actorPrefix swap) ++ ((actorRight swap) :: (actorLeft swap) :: (actorSuffix swap))) ->
  BlockBefore name key world error value nameEq keyEq (cursorTrace (contextCursor nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks)) early late
    (fst (contextTailWindow nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks early first)) (fst (contextTailWindow nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks late last))
contextTailOrder nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks early late first last ordered =
  o19BlockBeforeByCount (cursorTrace (contextCursor nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks))
    (fst (contextTailWindow nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks early first))
    (fst (contextTailWindow nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks late last))
    (contextRewriteBounds (snd (snd (snd (contextTailWindow nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks early first))))
      (fst (snd (contextTailWindow nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks late last)))
      (o19OrderedBoundaryLTE source (decomposedBlock blocks early (contextSourceTailMember swap first)) (decomposedBlock blocks late (contextSourceTailMember swap last))
        (decomposedBlocksFollowOrder blocks early late (contextSourceTailMember swap first)
          (contextSourceTailMember swap last)
            (replace {p = BeforeIn early late}
              (sym (trans (actorBeforeExact swap) (appendAssociative (actorPrefix swap) [(actorLeft swap), (actorRight swap)] (actorSuffix swap))))
              (o19BeforeChangePrefix ((actorPrefix swap) ++ [(actorRight swap), (actorLeft swap)])
                ((actorPrefix swap) ++ [(actorLeft swap), (actorRight swap)]) (actorSuffix swap)
                (replace {p = UniqueKeys}
                  (trans (actorAfterExact swap) (appendAssociative (actorPrefix swap) [(actorRight swap), (actorLeft swap)] (actorSuffix swap))) (o19ActualTargetUnique nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks))
                first (replace {p = BeforeIn early late}
                  (appendAssociative (actorPrefix swap) [(actorRight swap), (actorLeft swap)] (actorSuffix swap)) ordered))))))
