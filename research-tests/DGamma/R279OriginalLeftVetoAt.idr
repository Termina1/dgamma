module DGamma.R279OriginalLeftVetoAt

import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R279BodyRefusalIffNonLife
import DGamma.R279BodyOrchestrationAt
import DGamma.R279ReadBodyOrchestration

%default total
%unbound_implicits off

||| Interpret the already-returned left veto of R277 at its exact original
||| selected block. This adapter does not inspect R277 again or choose a
||| different tape, membership, branch or placement.
public export
0 r279OriginalLeftVetoAt :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, before, afterState, last : SystemState name key value world error} -> (source : Transitions first last) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  (edge : Transition before afterState) ->
  OccursIn edge (blockBody (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))) ->
  Not (transitionAction edge = LAdvance (actorLeft swap),
    Either (transitionTag edge = LIterTag) (transitionTag edge = LFinishTag)) ->
  R279BodyOrchestrationAt (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) edge
r279OriginalLeftVetoAt nameEq keyEq protocol swap source blocks bundle safety edge member refuses =
  r279ReadBodyOrchestration nameEq keyEq (actorLeft swap)
    (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) (replayAligned bundle) edge member
    (fst (r279BodyRefusalIffNonLife nameEq keyEq (actorLeft swap) (actorRight swap) source
      (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) (replayAligned bundle) edge member) refuses)
