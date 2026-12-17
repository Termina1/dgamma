module DGamma.CP5R216NativeRelease

import DGamma.Core
import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5GeneratedRetirementTransportSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5O19StableRootsSpike
import DGamma.CP5O19StableAlignmentSpike
import DGamma.CP5O19StableCrossTraceSpike
import DGamma.CP5O19StableMappedOrderSpike
import DGamma.CP5O19RootInputSeparationSpike
import DGamma.CP5O19CartesianLengthSpike
import DGamma.CP5O19ReachedBlocksSpike
import DGamma.CP5O19SurfaceSpike
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Build an A9 removal at the supplied physical cut. Generation is computed
||| from the genuine aligned prefix, not read from the final registry.
export
0 releasePacketFromSource :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, last : SystemState name key value world error} ->
  (trace : Transitions first last) ->
  AlignedTransitions name key world error value nameEq keyEq trace ->
  bindings (registry first) = [] ->
  (child, owner : name) -> (fiber : Fiber name key value world error) ->
  (hit : LocatedActionOccurrence (ORemove child) trace) ->
  lookupFiber {name} {key} {value} {world} {error} @{nameEq} child (registry (actionBeforeState hit)) = Just fiber ->
  fiberParent fiber = ChildOf owner ->
  (packet : LocatedGeneratedOrchestration name key world error value nameEq trace **
    (generatedRemoval packet = True, generatedActor packet = child,
     generatedParent packet = owner, generatedFiber packet = fiber,
     locatedActionOrdinal (generatedOccurrence packet) = locatedActionOrdinal hit))
releasePacketFromSource {name} {key} {world} {error} {value} nameEq keyEq trace aligned empty child owner fiber hit found parent =
  case generatedCompletePrefixScan name key world error value nameEq Z [] (beforeActionOccurrence hit) of
    (ordinal ** live ** scan) =>
      case currentDomainFromEmptyScan name key world error value nameEq keyEq (beforeActionOccurrence hit) ordinal live scan
        (fst (alignedAppendSplit (beforeActionOccurrence hit) (MoreTransitions (locatedTransition hit) (afterActionOccurrence hit))
          (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym (actionOccurrenceDecomposition hit)) aligned)))
        empty child fiber found of
        (stamp ** current) => (MkLocatedGeneratedOrchestration child True hit fiber owner found parent ordinal live scan stamp current **
          (Refl, Refl, Refl, Refl, Refl))

||| Frame the exact local occurrence, preserving its source state and adding
||| precisely the physical prefix length to its ordinal.
export
0 frameReleaseHit :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, lo, hi, last : SystemState name key value world error} ->
  {action : Action name key value world error} ->
  (prior : Transitions first lo) -> (core : Transitions lo hi) -> (later : Transitions hi last) ->
  {whole : Transitions first last} -> appendTransitions prior (appendTransitions core later) = whole ->
  (local : LocatedActionOccurrence action core) ->
  (global : LocatedActionOccurrence action whole **
    (actionBeforeState global = actionBeforeState local,
     locatedActionOrdinal global = transitionCount prior + locatedActionOrdinal local))
frameReleaseHit prior core later outer
  (MkLocatedActionOccurrence source target inside step tail exact inner) =
  (MkLocatedActionOccurrence source target (appendTransitions prior inside) step (appendTransitions tail later) exact
    (trans (appendTransitionsAssociative prior inside (MoreTransitions step (appendTransitions tail later)))
      (trans (cong (appendTransitions prior)
        (trans (sym (appendTransitionsAssociative inside (MoreTransitions step tail) later))
          (cong (\segment => appendTransitions segment later) inner))) outer)) **
    (Refl, o19TransitionCountAppend prior inside))

||| Frame an actual body occurrence through the block's own checked opening
||| and decomposition. The opening itself is counted as a physical step.
export
0 releaseHitThroughBlock :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {first, last : SystemState name key value world error} -> {trace : Transitions first last} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner trace) ->
  {action : Action name key value world error} -> (local : LocatedActionOccurrence action (blockBody block)) ->
  (global : LocatedActionOccurrence action trace **
    (actionBeforeState global = actionBeforeState local,
     locatedActionOrdinal global = transitionCount (prefixToBlockOpening block) + locatedActionOrdinal local))
releaseHitThroughBlock block local = frameReleaseHit (prefixToBlockOpening block) (blockBody block) (traceAfterBlock block)
  (trans (appendTransitionsAssociative (traceBeforeBlock block)
    (MoreTransitions (beginTransition (blockOpening block)) NoTransitions)
    (appendTransitions (blockBody block) (traceAfterBlock block))) (blockDecomposition block)) local

export
0 releaseHitInBounds :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {trace : Transitions first last} ->
  {action : Action name key value world error} -> (hit : LocatedActionOccurrence action trace) ->
  LT (locatedActionOrdinal hit) (transitionCount trace)
releaseHitInBounds (MkLocatedActionOccurrence source target prior step rest exact split) =
  replace {p = LT (transitionCount prior)}
    (trans (sym (o19TransitionCountAppend prior (MoreTransitions step rest))) (cong transitionCount split))
    (replace {p = \n => LTE n (transitionCount prior + S (transitionCount rest))}
      (trans (sym (plusSuccRightSucc (transitionCount prior) Z)) (cong S (plusZeroRightNeutral (transitionCount prior))))
      (plusLteMonotoneLeft (transitionCount prior) 1 (S (transitionCount rest)) (LTESucc LTEZero)))

||| The release proof and the A9 packet are tied to the same *physical* cut.
||| The selected owner, shared provision, and exact root head are not inferred
||| from the positions of matching action values.
public export
record BlockReleaseAnchor
  (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (keyEq : DecEq key) (owner : name)
  {first, last : SystemState name key value world error} {trace : Transitions first last}
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner trace) where
  constructor MkBlockReleaseAnchor
  0 anchorCut : SystemState name key value world error
  0 anchorCore : Transitions (blockStart block) anchorCut
  0 anchorTail : Transitions anchorCut (blockEnd block)
  0 anchorSplit : appendTransitions anchorCore anchorTail = blockBody block
  0 anchorCoreOwned : ActorLifecycleCore nameEq owner anchorCore
  0 anchorRoot : name
  0 anchorRootComponent : Component key value world error
  0 anchorSharedRelease : AttachedRelease name key world error value nameEq owner anchorCore anchorRootComponent
  0 anchorRootHit : LocatedActionOccurrence (OInsert anchorRoot Root anchorRootComponent) trace
  0 anchorRootAt : locatedActionOrdinal anchorRootHit = transitionCount (prefixToBlockOpening block) + transitionCount anchorCore
  0 anchorPacket : LocatedGeneratedOrchestration name key world error value nameEq trace
  0 anchorRemoval : generatedRemoval anchorPacket = True
  0 anchorChild : generatedActor anchorPacket = releasedChild anchorSharedRelease
  0 anchorOwner : generatedParent anchorPacket = owner
  0 anchorFiber : generatedFiber anchorPacket = releasedFiber anchorSharedRelease
  0 anchorAt : locatedActionOrdinal (generatedOccurrence anchorPacket) =
    transitionCount (prefixToBlockOpening block) + locatedActionOrdinal (releaseOccurrence anchorSharedRelease)

0 locateForcedRelease :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> {owner : name} ->
  {first, last : SystemState name key value world error} -> (trace : Transitions first last) ->
  AlignedTransitions name key world error value nameEq keyEq trace -> bindings (registry first) = [] ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner trace) ->
  {cut, following : SystemState name key value world error} ->
  (core : Transitions (blockStart block) cut) -> ActorLifecycleCore nameEq owner core ->
  (entry : Transition cut following) -> (remaining : Transitions following (blockEnd block)) ->
  (bodyExact : appendTransitions core (MoreTransitions entry remaining) = blockBody block) ->
  OrderedForcedRootBundle nameEq owner core [] (MoreTransitions entry remaining) ->
  BlockReleaseAnchor name key world error value nameEq keyEq owner block
locateForcedRelease {name} {key} {world} {error} {value} nameEq keyEq trace aligned empty block {cut} {following} core owned entry remaining bodyExact bundle =
  case firstForcedHeadOwnedRelease bundle of
    (root ** component ** (inserted, release)) =>
      case frameReleaseHit NoTransitions core (MoreTransitions entry remaining) bodyExact (releaseOccurrence release) of
        (bodyHit ** (sameBodySource, bodyAt)) =>
          case releaseHitThroughBlock block bodyHit of
            (wholeHit ** (sameGlobalSource, wholeAt)) =>
              case releasePacketFromSource nameEq keyEq trace aligned empty (releasedChild release) _ (releasedFiber release) wholeHit
                (replace {p = \state => lookupFiber {name} {key} {value} {world} {error} @{nameEq} (releasedChild release) (registry state) = Just (releasedFiber release)}
                  (sym (trans sameGlobalSource sameBodySource)) (releaseFound release)) (releaseParent release) of
                (packet ** (removal, child, ownerExact, fiber, packetAt)) =>
                  case releaseHitThroughBlock block (MkLocatedActionOccurrence cut following core entry remaining inserted bodyExact) of
                    (headHit ** (_, headAt)) =>
                      MkBlockReleaseAnchor cut core (MoreTransitions entry remaining) bodyExact owned root component release headHit headAt
                        packet removal child ownerExact fiber (trans packetAt (trans wholeAt (cong (transitionCount (prefixToBlockOpening block) +) bodyAt)))

0 scannedMarkExcludesEmptyTape :
  {name, key, world, error : Type} -> {value : key -> Type} -> (nameEq : DecEq name) ->
  (start : SystemState name key value world error) -> {last : SystemState name key value world error} ->
  (body : Transitions start last) -> StableRootTape nameEq body [] ->
  Not (hasExternalWord (fst (nativeStableRootTape nameEq start body)) = True)
scannedMarkExcludesEmptyTape nameEq start body emptyTape marked =
  case trans (sym (cong hasExternalWord (sameNativeRootWord (sameExternalOrchestrationReflexiveSpike nameEq body)
    (snd (nativeStableRootTape nameEq start body)) emptyTape))) marked of
    Refl impossible

0 locateMarkedGrammar :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> {owner : name} ->
  {first, last : SystemState name key value world error} -> (trace : Transitions first last) ->
  AlignedTransitions name key world error value nameEq keyEq trace -> bindings (registry first) = [] ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner trace) ->
  (body : Transitions (blockStart block) (blockEnd block)) ->
  body = blockBody block -> ActorLifecycleOnly nameEq owner body ->
  hasExternalWord (fst (nativeStableRootTape nameEq (blockStart block) body)) = True ->
  BlockReleaseAnchor name key world error value nameEq keyEq owner block
locateMarkedGrammar nameEq keyEq trace aligned empty block _ exact (ActorWithoutForcedRoots core owned) marked =
  void (scannedMarkExcludesEmptyTape nameEq (blockStart block) core (freeTape (o19ExpandedCoreNoRoot owned)) marked)
locateMarkedGrammar nameEq keyEq trace aligned empty block _ exact (ActorWithForcedRoots core owned NoTransitions bundle) marked =
  void (scannedMarkExcludesEmptyTape nameEq (blockStart block) (appendTransitions core NoTransitions)
    (appendRootTape NoTransitions (freeTape (o19ExpandedCoreNoRoot owned)) TapeEnd) marked)
locateMarkedGrammar nameEq keyEq trace aligned empty block _ exact (ActorWithForcedRoots core owned (MoreTransitions entry remaining) bundle) marked =
  locateForcedRelease nameEq keyEq trace aligned empty block core owned entry remaining exact bundle

||| Select either genuinely marked actor by its real membership, not by an
||| extra anchor slot in the block or a proposed target decomposition.
export
0 markedBlockRelease :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {first, last : SystemState name key value world error} -> (trace : Transitions first last) ->
  AlignedTransitions name key world error value nameEq keyEq trace -> bindings (registry first) = [] ->
  (roster : List name) -> UniqueActors roster ->
  (blocks : (actor : name) -> Elem actor roster -> LocatedOpenEpisodeBlock name key world error value nameEq keyEq actor trace) ->
  (actor : name) -> (member : Elem actor roster) -> nativeBlockMarked roster blocks actor = True ->
  BlockReleaseAnchor name key world error value nameEq keyEq actor (blocks actor member)
markedBlockRelease {nameEq} {keyEq} trace aligned empty roster unique blocks actor member marked =
  locateMarkedGrammar nameEq keyEq trace aligned empty (blocks actor member) (blockBody (blocks actor member)) Refl
    (blockActorOnly (blocks actor member))
    (trans (cong hasExternalWord (sameNativeRootWord (sameExternalOrchestrationReflexiveSpike nameEq (blockBody (blocks actor member)))
      (snd (nativeStableRootTape nameEq (blockStart (blocks actor member)) (blockBody (blocks actor member))))
      (snd (nativeBlockRootTape (blocks actor member)))))
      (trans (sym (nativeBlockMarkCorrect roster unique blocks actor member)) marked))

0 r216ShiftStrict : (base, x, y : Nat) -> LT x y -> LT (base + x) (base + y)
r216ShiftStrict base x y earlier =
  replace {p = \n => LTE n (base + y)} (sym (plusSuccRightSucc base x))
    (plusLteMonotoneLeft base (S x) y earlier)

export
0 releaseBeforeForcedRoot :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {first, last : SystemState name key value world error} -> {trace : Transitions first last} ->
  {block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner trace} ->
  (anchor : BlockReleaseAnchor name key world error value nameEq keyEq owner block) ->
  LT (locatedActionOrdinal (generatedOccurrence (anchorPacket anchor))) (locatedActionOrdinal (anchorRootHit anchor))
releaseBeforeForcedRoot {block} anchor =
  replace {p = \n => LT n (locatedActionOrdinal (anchorRootHit anchor))} (sym (anchorAt anchor))
    (replace {p = LT (transitionCount (prefixToBlockOpening block) + locatedActionOrdinal (releaseOccurrence (anchorSharedRelease anchor)))}
      (sym (anchorRootAt anchor))
      (r216ShiftStrict (transitionCount (prefixToBlockOpening block)) _ _ (releaseHitInBounds (releaseOccurrence (anchorSharedRelease anchor)))))

export
0 anchoredReleaseRange :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {first, last : SystemState name key value world error} -> {trace : Transitions first last} ->
  {block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner trace} ->
  (anchor : BlockReleaseAnchor name key world error value nameEq keyEq owner block) ->
  (LTE (transitionCount (traceBeforeBlock block)) (locatedActionOrdinal (generatedOccurrence (anchorPacket anchor))),
   LT (locatedActionOrdinal (generatedOccurrence (anchorPacket anchor))) (transitionCount (prefixThroughBlock block)))
anchoredReleaseRange {block} anchor =
  (replace {p = LTE (transitionCount (traceBeforeBlock block))} (sym (anchorAt anchor))
    (transitive (replace {p = LTE (transitionCount (traceBeforeBlock block))}
      (sym (o19TransitionCountAppend (traceBeforeBlock block) (MoreTransitions (beginTransition (blockOpening block)) NoTransitions)))
      (lteAddRight (transitionCount (traceBeforeBlock block)))) (lteAddRight (transitionCount (prefixToBlockOpening block)))),
   transitive (releaseBeforeForcedRoot anchor)
    (replace {p = \n => LTE n (transitionCount (prefixThroughBlock block))} (sym (anchorRootAt anchor))
      (replace {p = LTE (transitionCount (prefixToBlockOpening block) + transitionCount (anchorCore anchor))}
        (sym (o19TransitionCountAppend (prefixToBlockOpening block) (blockBody block)))
        (plusLteMonotoneLeft (transitionCount (prefixToBlockOpening block)) _ _
          (replace {p = LTE (transitionCount (anchorCore anchor))}
            (trans (sym (o19TransitionCountAppend (anchorCore anchor) (anchorTail anchor))) (cong transitionCount (anchorSplit anchor)))
            (lteAddRight (transitionCount (anchorCore anchor))))))))

||| Any authentic hits within ordered disjoint blocks have strict order.
||| No condition on the later block's root tape is required.
export
0 releaseRangesFollowBlocks :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} -> {keyEq : DecEq key} -> {a, b : name} ->
  {first, last : SystemState name key value world error} -> (trace : Transitions first last) ->
  (left : LocatedOpenEpisodeBlock name key world error value nameEq keyEq a trace) ->
  (right : LocatedOpenEpisodeBlock name key world error value nameEq keyEq b trace) ->
  BlockBefore name key world error value nameEq keyEq trace a b left right ->
  (i, j : Nat) -> LT i (transitionCount (prefixThroughBlock left)) -> LTE (transitionCount (traceBeforeBlock right)) j -> LT i j
releaseRangesFollowBlocks trace left right order i j below above =
  transitive below (transitive (o19OrderedBoundaryLTE trace left right order) above)

export
0 anchoredReleasesFollowSupport :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} -> {keyEq : DecEq key} -> {a, b : name} ->
  {first, last : SystemState name key value world error} -> (trace : Transitions first last) -> {roster : List name} ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq roster trace) ->
  (aIn : Elem a roster) -> (bIn : Elem b roster) -> BeforeIn a b roster ->
  (left : BlockReleaseAnchor name key world error value nameEq keyEq a (decomposedBlock blocks a aIn)) ->
  (right : BlockReleaseAnchor name key world error value nameEq keyEq b (decomposedBlock blocks b bIn)) ->
  LT (locatedActionOrdinal (generatedOccurrence (anchorPacket left))) (locatedActionOrdinal (generatedOccurrence (anchorPacket right)))
anchoredReleasesFollowSupport {a} {b} trace blocks aIn bIn before left right =
  releaseRangesFollowBlocks trace (decomposedBlock blocks a aIn) (decomposedBlock blocks b bIn)
    (decomposedBlocksFollowOrder blocks a b aIn bIn before) _ _ (snd (anchoredReleaseRange left)) (fst (anchoredReleaseRange right))
