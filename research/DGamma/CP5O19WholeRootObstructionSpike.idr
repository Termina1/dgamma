module DGamma.CP5O19WholeRootObstructionSpike

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.CP5O19ExpandedCartesianSpike
import DGamma.CP5O19SanctionedOpeningGuardSpike
import DGamma.CP5RawClosingRankSpike
import DGamma.CP5UniqueRawNameInsertions
import Data.Maybe
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Only root births enter the projected input word. Root controls, yielded
||| births and lifecycle actions contribute nothing to this projection.
public export
o19RootBirthHead :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  Action name key value world error -> List name
o19RootBirthHead (OInsert root Root component) = [root]
o19RootBirthHead (OInsert child (ChildOf parent) component) = []
o19RootBirthHead (ORetire owner) = []
o19RootBirthHead (ORemove owner) = []
o19RootBirthHead (LBegin owner) = []
o19RootBirthHead (LAdvance owner) = []
o19RootBirthHead (LDivert owner) = []
o19RootBirthHead (LLeave owner) = []
o19RootBirthHead (LUnload owner) = []

public export
0 o19RootBirthWord :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} ->
  Transitions first last -> List name
o19RootBirthWord NoTransitions = []
o19RootBirthWord (MoreTransitions step rest) =
  o19RootBirthHead (transitionAction step) ++ o19RootBirthWord rest

0 o19InternalBirthHead :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {first, next : SystemState name key value world error} ->
  (step : Transition first next) -> (RootOrchestrationStep nameEq step -> Void) ->
  o19RootBirthHead (transitionAction step) = []
o19InternalBirthHead step excluded = actionShape (transitionAction step) Refl
  where
    0 actionShape : (observed : Action name key value world error) ->
      transitionAction step = observed -> o19RootBirthHead observed = []
    actionShape (OInsert root Root component) exact = void (excluded (RootInsertStep exact))
    actionShape (OInsert child (ChildOf parent) component) exact = Refl
    actionShape (ORetire owner) exact = Refl
    actionShape (ORemove owner) exact = Refl
    actionShape (LBegin owner) exact = Refl
    actionShape (LAdvance owner) exact = Refl
    actionShape (LDivert owner) exact = Refl
    actionShape (LLeave owner) exact = Refl
    actionShape (LUnload owner) exact = Refl

export
0 o19ExternalPreservesRootBirths :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {a, b, c, d : SystemState name key value world error} ->
  {original : Transitions a b} -> {swapped : Transitions c d} ->
  SameExternalOrchestration nameEq original swapped ->
  o19RootBirthWord original = o19RootBirthWord swapped
o19ExternalPreservesRootBirths SameExternalOrchestrationEnd = Refl
o19ExternalPreservesRootBirths (SkipLeftInternal step rest excluded tail) =
  rewrite o19InternalBirthHead step excluded in o19ExternalPreservesRootBirths tail
o19ExternalPreservesRootBirths (SkipRightInternal step rest excluded tail) =
  rewrite o19InternalBirthHead step excluded in o19ExternalPreservesRootBirths tail
o19ExternalPreservesRootBirths (MatchExternalInput action left leftRest leftRoot right rightRest rightRoot leftExact rightExact tail) =
  rewrite leftExact in rewrite rightExact in
    cong (o19RootBirthHead action ++) (o19ExternalPreservesRootBirths tail)

0 o19RootBirthWordAppend :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {a, b, c : SystemState name key value world error} ->
  (prior : Transitions a b) -> (later : Transitions b c) ->
  o19RootBirthWord (appendTransitions prior later) = o19RootBirthWord prior ++ o19RootBirthWord later
o19RootBirthWordAppend NoTransitions later = Refl
o19RootBirthWordAppend (MoreTransitions step rest) later =
  trans (cong (o19RootBirthHead (transitionAction step) ++) (o19RootBirthWordAppend rest later))
    (appendAssociative (o19RootBirthHead (transitionAction step)) (o19RootBirthWord rest) (o19RootBirthWord later))

0 o19StripBirthPrefix :
  {item : Type} -> (prior : List item) -> {left, right : List item} ->
  prior ++ left = prior ++ right -> left = right
o19StripBirthPrefix [] equal = equal
o19StripBirthPrefix (head :: rest) equal = o19StripBirthPrefix rest (cong (drop 1) equal)

||| No local pair-input relation is assumed. The actual adjacent result's
||| external relation is over the entire trace, including the replayed tail.
export
0 o19AdjacentRootBirthsAgree :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, a, b, c, finalState : SystemState name key value world error} ->
  {original : Transitions initial finalState} ->
  (prior : Transitions initial a) -> (left : Transition a b) -> (right : Transition b c) ->
  (later : Transitions c finalState) ->
  (diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right) ->
  (result : AdjacentSwapResult name key world error value protocol nameEq keyEq original prior left right later diamond) ->
  {leftRoot, rightRoot : name} -> {leftComponent, rightComponent : Component key value world error} ->
  transitionAction left = OInsert leftRoot Root leftComponent ->
  transitionAction right = OInsert rightRoot Root rightComponent -> leftRoot = rightRoot
o19AdjacentRootBirthsAgree prior left right later diamond result leftExact rightExact =
  fst (consInjective (trans (sym originalHead) (trans withoutPrefix swappedHead)))
  where
    0 originalHead : o19RootBirthWord (MoreTransitions left (MoreTransitions right later)) =
      leftRoot :: o19RootBirthWord (MoreTransitions right later)
    originalHead = cong (++ o19RootBirthWord (MoreTransitions right later)) (cong o19RootBirthHead leftExact)
    0 swappedHead : o19RootBirthWord (MoreTransitions (movedRight diamond) (MoreTransitions (movedLeft diamond) (replayedSuffix result))) =
      rightRoot :: o19RootBirthWord (MoreTransitions (movedLeft diamond) (replayedSuffix result))
    swappedHead = cong (++ o19RootBirthWord (MoreTransitions (movedLeft diamond) (replayedSuffix result)))
      (cong o19RootBirthHead (trans (movedRightAction diamond) rightExact))
    0 withoutPrefix : o19RootBirthWord (MoreTransitions left (MoreTransitions right later)) =
      o19RootBirthWord (MoreTransitions (movedRight diamond) (MoreTransitions (movedLeft diamond) (replayedSuffix result)))
    withoutPrefix = o19StripBirthPrefix (o19RootBirthWord prior)
      (trans (sym (o19RootBirthWordAppend prior (MoreTransitions left (MoreTransitions right later))))
        (trans (cong o19RootBirthWord (originalDecomposition result))
          (trans (o19ExternalPreservesRootBirths (swappedSameExternalInputs result))
            (trans (cong o19RootBirthWord (swappedDecomposition result))
              (o19RootBirthWordAppend prior (MoreTransitions (movedRight diamond) (MoreTransitions (movedLeft diamond) (replayedSuffix result))))))))

||| Equality is obtained by the single-valued native trace lookup at one
||| ordinal. The reverse implication (action equality gives a position) is
||| neither needed nor valid in the presence of repeated action values.
export
0 o19SameOrdinalAction :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} ->
  (trace : Transitions first last) -> {left, right : Action name key value world error} ->
  (a : LocatedActionOccurrence left trace) -> (b : LocatedActionOccurrence right trace) ->
  locatedActionOrdinal a = locatedActionOrdinal b -> left = right
o19SameOrdinalAction {name} {key} {world} {error} {value} trace {left} {right} a b index =
  justInjective (trans (sym (rawClosingActionAtLocated name key world error value trace left a))
    (trans (cong (\position => rawClosingActionAt name key world error value position trace) index)
      (rawClosingActionAtLocated name key world error value trace right b)))

0 o19CrossingSourceAction :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {a, b, c, d : SystemState name key value world error} ->
  {source : Transitions a b} -> {current : Transitions c d} ->
  {origins : ActionRegistrationReplayCorrespondence name key world error value source current} ->
  {block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq actor source} ->
  {position, node : Nat} -> {action : Action name key value world error} ->
  NodeCrossesSourceBlockPosition name key world error value nameEq keyEq source current origins block position action node ->
  (actual : O19OccurrenceAt name key world error value source (transitionCount (traceBeforeBlock block) + position)) ->
  action = atAction actual
o19CrossingSourceAction {source} {origins} label actual =
  o19SameOrdinalAction source (replayActionOrigin origins (currentNodeOccurrence label)) (atLocation actual)
    (trans (sourceNodeIsExactBlockPosition label) (sym (atOrdinal actual)))

0 o19CrossedRootCoordinatesAgree :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {a, b, first, last, reached : SystemState name key value world error} ->
  {source : Transitions a b} -> {current : Transitions first last} -> {target : Transitions first reached} ->
  {origins : ActionRegistrationReplayCorrespondence name key world error value source current} ->
  {leftActor, rightActor : name} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftActor source} ->
  {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightActor source} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq current target} ->
  {positions : List (Nat, Nat)} -> {leftPos, rightPos : Nat} ->
  DerivationCrossesBlockPositions name key world error value protocol nameEq keyEq source leftBlock rightBlock origins chain positions ->
  Elem (leftPos, rightPos) positions ->
  (leftHit : O19OccurrenceAt name key world error value source (transitionCount (traceBeforeBlock leftBlock) + leftPos)) ->
  (rightHit : O19OccurrenceAt name key world error value source (transitionCount (traceBeforeBlock rightBlock) + rightPos)) ->
  {leftRoot, rightRoot : name} -> {leftComponent, rightComponent : Component key value world error} ->
  atAction leftHit = OInsert leftRoot Root leftComponent ->
  atAction rightHit = OInsert rightRoot Root rightComponent -> leftRoot = rightRoot
o19CrossedRootCoordinatesAgree BlockCrossingsDone member leftHit rightHit leftExact rightExact = void (uninhabited member)
o19CrossedRootCoordinatesAgree
  (BlockCrossingsStep original prior left right later orientation diamond result target rest origins leftLabel rightLabel positions labels)
  Here leftHit rightHit leftExact rightExact =
    o19AdjacentRootBirthsAgree prior left right later diamond result
      (trans (o19CrossingSourceAction leftLabel leftHit) leftExact)
      (trans (o19CrossingSourceAction rightLabel rightHit) rightExact)
o19CrossedRootCoordinatesAgree
  (BlockCrossingsStep original prior left right later orientation diamond result target rest origins leftLabel rightLabel positions labels)
  (There member) leftHit rightHit leftExact rightExact =
    o19CrossedRootCoordinatesAgree labels member leftHit rightHit leftExact rightExact

||| Necessary at the Whole conclusion, regardless of how its adjacent
||| results were produced. The premises identify two native source positions;
||| they do not supply a local pair obstruction or a second reached trace.
export
0 o19WholeSelectedRootBirthsAgree :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {sourceOrder, targetOrder : List name} -> {swap : AdjacentActorOrderSwap name sourceOrder targetOrder} ->
  {first, sourceLast, targetLast : SystemState name key value world error} ->
  {source : Transitions first sourceLast} -> {target : Transitions first targetLast} ->
  {blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source} ->
  {bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source} ->
  {safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle} ->
  (whole : WholeBlockSwapDerivation name key world error value protocol nameEq keyEq swap source blocks bundle safety target) ->
  (leftPos, rightPos : Nat) ->
  (leftBound : LT leftPos (actorBlockTransitionCount (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)))) ->
  (rightBound : LT rightPos (actorBlockTransitionCount (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)))) ->
  {leftRoot, rightRoot : name} -> {leftComponent, rightComponent : Component key value world error} ->
  atAction (o19SelectBlockOrdinal (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) leftPos leftBound) = OInsert leftRoot Root leftComponent ->
  atAction (o19SelectBlockOrdinal (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)) rightPos rightBound) = OInsert rightRoot Root rightComponent ->
  leftRoot = rightRoot
o19WholeSelectedRootBirthsAgree {swap} {blocks} {safety} whole leftPos rightPos leftBound rightBound leftExact rightExact =
  o19CrossedRootCoordinatesAgree (blockCrossingLabels whole)
    (everyBlockPairCrossed whole leftPos rightPos leftBound rightBound)
    (o19SelectBlockOrdinal (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) leftPos leftBound)
    (o19SelectBlockOrdinal (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)) rightPos rightBound)
    leftExact rightExact

||| With unique births even the equal-name case is impossible: the two
||| sanctioned source ranges are position-disjoint. This is a necessary
||| restriction on Whole, not an inhabitant or refutation of its antecedents.
export
0 o19WholeNoTwoSelectedRootBirths :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {sourceOrder, targetOrder : List name} -> {swap : AdjacentActorOrderSwap name sourceOrder targetOrder} ->
  {first, sourceLast, targetLast : SystemState name key value world error} ->
  {source : Transitions first sourceLast} -> {target : Transitions first targetLast} ->
  {blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source} ->
  {bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source} ->
  {safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle} ->
  (whole : WholeBlockSwapDerivation name key world error value protocol nameEq keyEq swap source blocks bundle safety target) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  (leftPos, rightPos : Nat) ->
  (leftBound : LT leftPos (actorBlockTransitionCount (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)))) ->
  (rightBound : LT rightPos (actorBlockTransitionCount (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)))) ->
  {leftRoot, rightRoot : name} -> {leftComponent, rightComponent : Component key value world error} ->
  atAction (o19SelectBlockOrdinal (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) leftPos leftBound) = OInsert leftRoot Root leftComponent ->
  atAction (o19SelectBlockOrdinal (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)) rightPos rightBound) = OInsert rightRoot Root rightComponent ->
  Void
o19WholeNoTwoSelectedRootBirths {source} {swap} {blocks} {safety} whole unique leftPos rightPos leftBound rightBound leftExact rightExact =
  case o19WholeSelectedRootBirthsAgree whole leftPos rightPos leftBound rightBound leftExact rightExact of
    Refl => impossibleAt (o19SelectBlockOrdinal (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) leftPos leftBound)
      (o19SelectBlockOrdinal (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)) rightPos rightBound) leftExact rightExact
  where
    0 impossibleAt :
      (leftHit : O19OccurrenceAt name key world error value source
        (transitionCount (traceBeforeBlock (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))) + leftPos)) ->
      (rightHit : O19OccurrenceAt name key world error value source
        (transitionCount (traceBeforeBlock (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) + rightPos)) ->
      atAction leftHit = OInsert leftRoot Root leftComponent ->
      atAction rightHit = OInsert leftRoot Root rightComponent -> Void
    impossibleAt (MkO19OccurrenceAt _ leftLoc leftOrdinal) (MkO19OccurrenceAt _ rightLoc rightOrdinal) Refl Refl =
      wholeSelectedCoordinateAliasImpossible whole leftPos rightPos leftBound rightBound
        (trans (sym leftOrdinal) (trans (uniqueInsertionPosition unique leftRoot Root Root leftComponent rightComponent leftLoc rightLoc) rightOrdinal))

||| Empty prior history excludes an initial Retire/Remove. Any inhabited
||| nonempty ordered tail therefore has a native first Root insertion.
export
0 o19EmptyHistoryTailBirth :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {owner : name} ->
  {coreStart, coreEnd, a, b : SystemState name key value world error} ->
  {core : Transitions coreStart coreEnd} ->
  (tail : Transitions a b) -> OrderedForcedRootBundle nameEq owner core [] tail ->
  LT Z (transitionCount tail) ->
  (root : name ** component : Component key value world error **
    occurrence : LocatedActionOccurrence (OInsert root Root component) tail ** locatedActionOrdinal occurrence = Z)
o19EmptyHistoryTailBirth NoTransitions ForcedBundleEnd bound = void (uninhabited bound)
o19EmptyHistoryTailBirth _ (ForcedBundleInsert root component edge rest inserted forced later) bound =
  (root ** component ** MkLocatedActionOccurrence _ _ NoTransitions edge rest inserted Refl ** Refl)
o19EmptyHistoryTailBirth _ (ForcedBundleRetire root fiber edge rest prior found parent controlled later) bound =
  void (uninhabited prior)
o19EmptyHistoryTailBirth _ (ForcedBundleRemove root fiber edge rest prior found parent controlled later) bound =
  void (uninhabited prior)

||| An actual attached core/tail cut in the source yields a root birth at
||| the exact first tail coordinate, counting the native Begin. No action
||| membership is promoted to positional identity.
export
0 o19RootBirthAtAttachedStart :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {first, last, coreEnd : SystemState name key value world error} ->
  {source : Transitions first last} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner source) ->
  (core : Transitions (blockStart block) coreEnd) -> (tail : Transitions coreEnd (blockEnd block)) ->
  appendTransitions core tail = blockBody block ->
  OrderedForcedRootBundle nameEq owner core [] tail -> LT Z (transitionCount tail) ->
  (position : Nat ** bound : LT position (actorBlockTransitionCount block) **
    root : name ** component : Component key value world error **
    (atAction (o19SelectBlockOrdinal block position bound) = OInsert root Root component,
        position = S (transitionCount core)))
o19RootBirthAtAttachedStart {source} block core tail bodyExact grammar nonempty =
  case o19EmptyHistoryTailBirth tail grammar nonempty of
    (root ** component ** occurrence ** headIndex) =>
      case o19EmbedLocatedTagged (actorBlockTrace block)
        (MoreTransitions (beginTransition (blockOpening block)) core) tail NoTransitions
        (trans (cong (appendTransitions (MoreTransitions (beginTransition (blockOpening block)) core)) (dropEmpty tail))
          (cong (MoreTransitions (beginTransition (blockOpening block))) bodyExact)) occurrence of
          (local ** (embeddedIndex, _)) => witness root component local (o19LocatedOrdinalBound local)
            (trans embeddedIndex (trans (cong (S (transitionCount core) +) headIndex) (plusZeroRightNeutral (S (transitionCount core)))))
  where
    0 dropEmpty : {a, b : SystemState name key value world error} -> (spine : Transitions a b) ->
      appendTransitions spine NoTransitions = spine
    dropEmpty NoTransitions = Refl
    dropEmpty (MoreTransitions step rest) = cong (MoreTransitions step) (dropEmpty rest)
    0 witness : (root : name) -> (component : Component key value world error) ->
      (local : LocatedActionOccurrence (OInsert root Root component) (actorBlockTrace block)) ->
      (bound : LT (locatedActionOrdinal local) (actorBlockTransitionCount block)) ->
      locatedActionOrdinal local = S (transitionCount core) ->
      (position : Nat ** bound : LT position (actorBlockTransitionCount block) **
        root : name ** component : Component key value world error **
        (atAction (o19SelectBlockOrdinal block position bound) = OInsert root Root component,
        position = S (transitionCount core)))
    witness root component local bound exact =
      case o19EmbedLocatedTagged source (traceBeforeBlock block) (actorBlockTrace block) (traceAfterBlock block)
        (blockDecomposition block) local of
          (global ** (ordinal, tag)) =>
            (locatedActionOrdinal local ** bound ** root ** component **
              (o19SameOrdinalAction source (atLocation (o19SelectBlockOrdinal block (locatedActionOrdinal local) bound)) global
                (trans (atOrdinal (o19SelectBlockOrdinal block (locatedActionOrdinal local) bound)) (sym ordinal)), exact))

||| Structural form of the necessary condition: two physically nonempty
||| original ordered tails, one per selected block, rule out any Whole on
||| the uniquely born source. No construction of such a source is asserted.
export
0 o19WholeNoTwoNonemptyForcedTails :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {sourceOrder, targetOrder : List name} -> {swap : AdjacentActorOrderSwap name sourceOrder targetOrder} ->
  {first, sourceLast, targetLast, leftCoreEnd, rightCoreEnd : SystemState name key value world error} ->
  {source : Transitions first sourceLast} -> {target : Transitions first targetLast} ->
  {blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source} ->
  {bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source} ->
  {safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle} ->
  (whole : WholeBlockSwapDerivation name key world error value protocol nameEq keyEq swap source blocks bundle safety target) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  (leftCore : Transitions (blockStart (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))) leftCoreEnd) ->
  (leftTail : Transitions leftCoreEnd (blockEnd (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)))) ->
  appendTransitions leftCore leftTail = blockBody (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) ->
  OrderedForcedRootBundle nameEq (actorLeft swap) leftCore [] leftTail -> LT Z (transitionCount leftTail) ->
  (rightCore : Transitions (blockStart (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) rightCoreEnd) ->
  (rightTail : Transitions rightCoreEnd (blockEnd (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)))) ->
  appendTransitions rightCore rightTail = blockBody (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)) ->
  OrderedForcedRootBundle nameEq (actorRight swap) rightCore [] rightTail -> LT Z (transitionCount rightTail) -> Void
o19WholeNoTwoNonemptyForcedTails {swap} {blocks} {safety} whole unique leftCore leftTail leftExact leftForced leftNonempty rightCore rightTail rightExact rightForced rightNonempty =
  case o19RootBirthAtAttachedStart (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))
    leftCore leftTail leftExact leftForced leftNonempty of
      (leftPos ** leftBound ** leftRoot ** leftComponent ** (leftBirth, _)) =>
        case o19RootBirthAtAttachedStart (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))
          rightCore rightTail rightExact rightForced rightNonempty of
            (rightPos ** rightBound ** rightRoot ** rightComponent ** (rightBirth, _)) =>
              o19WholeNoTwoSelectedRootBirths whole unique leftPos rightPos leftBound rightBound leftBirth rightBirth
