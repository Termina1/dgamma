module DGamma.CP5O19StableOperationalSpike

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19StableAlignmentSpike
import DGamma.CP5O19RootInputSeparationSpike
import DGamma.CP5O19StableRootsSpike
import DGamma.CP5O19StableCrossTraceSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5O19AttachedPairsSpike
import DGamma.CP5O19PaperLeftGrammarSpike
import DGamma.CP5O19OneSidedColumnsSpike
import DGamma.CP5O19ExpandedCartesianSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5ConfluenceLocalDiamondSpike
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Native order syntax for one *selected* stable exchange. It deliberately
||| contains neither safety nor any operational result.
public export
record StableActorSwap (name : Type) (marked : name -> Bool) (source, goal : List name) where
  constructor MkStableActorSwap
  selectedOrderSwap : AdjacentActorOrderSwap name source goal
  0 selectedFree : Either (marked (actorLeft selectedOrderSwap) = False) (marked (actorRight selectedOrderSwap) = False)

export
nativeStableActorSwap : {name : Type} -> {marked : name -> Bool} -> {source, goal : List name} ->
  (step : StableExchange marked source goal) -> (0 unique : UniqueActors source) ->
  StableActorSwap name marked source goal
nativeStableActorSwap (ExchangeFree front left right back allowed) unique =
  MkStableActorSwap (MkAdjacentActorOrderSwap front left right back Refl Refl
    (uniqueAdjacentActors front left right back unique)) allowed

||| Consume mark/lookup coherence at the two indices *actually selected* by
||| safety. The native body proof cannot accidentally describe another member.
export
0 nativeSelectedBodiesPermit : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, goal : List name} -> {first, last : SystemState name key value world error} ->
  (trace : Transitions first last) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder trace) ->
  (0 unique : UniqueActors sourceOrder) ->
  (selection : StableActorSwap name (nativeBlockMarked sourceOrder (decomposedBlock blocks)) sourceOrder goal) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq trace) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq (selectedOrderSwap selection) trace blocks bundle) ->
  O19AtMostOneExternalBlock nameEq
    (blockBody (decomposedBlock blocks (actorLeft (selectedOrderSwap selection)) (safetyLeftInOrder safety)))
    (blockBody (decomposedBlock blocks (actorRight (selectedOrderSwap selection)) (safetyRightInOrder safety)))
nativeSelectedBodiesPermit nameEq keyEq protocol {sourceOrder} trace blocks unique selection bundle safety =
  selectedTapePermit (fst (nativeBlockRootTape left)) (fst (nativeBlockRootTape right))
    (snd (nativeBlockRootTape left)) (snd (nativeBlockRootTape right))
    (case selectedFree selection of
      Left free => Left (trans (sym (nativeBlockMarkCorrect sourceOrder unique (decomposedBlock blocks)
        (actorLeft (selectedOrderSwap selection)) (safetyLeftInOrder safety))) free)
      Right free => Right (trans (sym (nativeBlockMarkCorrect sourceOrder unique (decomposedBlock blocks)
        (actorRight (selectedOrderSwap selection)) (safetyRightInOrder safety))) free))
  where
    0 left : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorLeft (selectedOrderSwap selection)) trace
    left = decomposedBlock blocks (actorLeft (selectedOrderSwap selection)) (safetyLeftInOrder safety)
    0 right : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorRight (selectedOrderSwap selection)) trace
    right = decomposedBlock blocks (actorRight (selectedOrderSwap selection)) (safetyRightInOrder safety)

0 noRootWithOpening : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last : SystemState name key value world error} -> {trace : Transitions first last} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq actor trace) ->
  NoRootOrchestration nameEq (blockBody block) -> NoRootOrchestration nameEq (actorBlockTrace block)
noRootWithOpening block bodyFree = NoRootOrchestrationStep (beginTransition (blockOpening block))
  (blockBody block) (\root => absurd (o19AttachedRootNonLifecycle root)) bodyFree

export
0 nativeSelectedBlocksPermit : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, goal : List name} -> {first, last : SystemState name key value world error} ->
  (trace : Transitions first last) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder trace) ->
  (0 unique : UniqueActors sourceOrder) ->
  (selection : StableActorSwap name (nativeBlockMarked sourceOrder (decomposedBlock blocks)) sourceOrder goal) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq trace) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq (selectedOrderSwap selection) trace blocks bundle) ->
  O19AtMostOneExternalBlock nameEq
    (actorBlockTrace (decomposedBlock blocks (actorLeft (selectedOrderSwap selection)) (safetyLeftInOrder safety)))
    (actorBlockTrace (decomposedBlock blocks (actorRight (selectedOrderSwap selection)) (safetyRightInOrder safety)))
nativeSelectedBlocksPermit nameEq keyEq protocol trace blocks unique selection bundle safety =
  case nativeSelectedBodiesPermit nameEq keyEq protocol trace blocks unique selection bundle safety of
    Left free => Left (noRootWithOpening (decomposedBlock blocks (actorLeft (selectedOrderSwap selection)) (safetyLeftInOrder safety)) free)
    Right free => Right (noRootWithOpening (decomposedBlock blocks (actorRight (selectedOrderSwap selection)) (safetyRightInOrder safety)) free)

export
singleStableExchange : {a : Type} -> {marked : a -> Bool} -> {source, goal : List a} ->
  (plan : StablePath marked source goal) -> (0 single : alignmentLength plan = 1) ->
  StableExchange marked source goal
singleStableExchange AlignmentDone single = void (case single of Refl impossible)
singleStableExchange (AlignmentNext step AlignmentDone) single = step
singleStableExchange (AlignmentNext step (AlignmentNext next rest)) single =
  void (case single of Refl impossible)

||| Restricted right-attached branch: the original R212 producer supplies the
||| operational run, INCLUDING reconstruction of arbitrary untouched source
||| grammar. The selection supplies the independently derived structural
||| license. The R212 source-only labels/domain are explicit, not imported
||| from a target trace or inferred from root freeness.
export
0 stableRightAttachedOperational : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, goal : List name} -> {first, last : SystemState name key value world error} ->
  (trace : Transitions first last) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder trace) ->
  (0 uniqueActors : UniqueActors sourceOrder) ->
  (selection : StableActorSwap name (nativeBlockMarked sourceOrder (decomposedBlock blocks)) sourceOrder goal) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq trace) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq (selectedOrderSwap selection) trace blocks bundle) ->
  (0 uniqueBirths : UniqueRawNameInsertions name key world error value nameEq keyEq trace) ->
  O19LocalLabels (O19OwnedPaperLabel (actorLeft (selectedOrderSwap selection)))
    (actorBlockTrace (decomposedBlock blocks (actorLeft (selectedOrderSwap selection)) (safetyLeftInOrder safety))) ->
  O19SelectedAttachedBody name key world error value nameEq (actorRight (selectedOrderSwap selection)) (actorLeft (selectedOrderSwap selection))
    (blockBody (decomposedBlock blocks (actorRight (selectedOrderSwap selection)) (safetyRightInOrder safety))) ->
  (O19AtMostOneExternalBlock nameEq
    (actorBlockTrace (decomposedBlock blocks (actorLeft (selectedOrderSwap selection)) (safetyLeftInOrder safety)))
    (actorBlockTrace (decomposedBlock blocks (actorRight (selectedOrderSwap selection)) (safetyRightInOrder safety))),
    OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq (selectedOrderSwap selection) trace blocks bundle safety)
stableRightAttachedOperational nameEq keyEq protocol trace blocks uniqueActors selection bundle safety uniqueBirths labels attached =
  (nativeSelectedBlocksPermit nameEq keyEq protocol trace blocks uniqueActors selection bundle safety,
   snd (o19OperationalOneSidedAttachedPaperLeft nameEq keyEq protocol (selectedOrderSwap selection)
     trace blocks bundle safety uniqueBirths labels attached))

export
0 ownedFreeBodyMarksFree : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {first, last : SystemState name key value world error} ->
  {trace : Transitions first last} -> (order : List name) -> (0 unique : UniqueActors order) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq order trace) ->
  (actor : name) -> (member : Elem actor order) ->
  NoRootOrchestration nameEq (blockBody (decomposedBlock blocks actor member)) ->
  nativeBlockMarked order (decomposedBlock blocks) actor = False
ownedFreeBodyMarksFree {nameEq} order unique blocks actor member free =
  trans (nativeBlockMarkCorrect order unique (decomposedBlock blocks) actor member)
    (cong hasExternalWord (sameNativeRootWord
      (sameExternalOrchestrationReflexiveSpike nameEq (blockBody (decomposedBlock blocks actor member)))
      (snd (nativeBlockRootTape (decomposedBlock blocks actor member))) (freeTape free)))
