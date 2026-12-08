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
import DGamma.CP5O19AttachedPairsSpike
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
